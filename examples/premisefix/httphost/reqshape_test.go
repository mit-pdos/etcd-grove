package httphost

// The request struct of http.reqRestRaw (Proof/net/http/Boundary.lean; 2026-12-28).
//
// Decision. NewRequest_spec's request is a struct whose fields are zero but for those reqShape names, and nothing
// writes it again: net/http's client writes only copies (go1.27.3 client.go:238-264, transport.go:809-838).
//
// Evidence: measured (go test -race, Go 1.27.3 linux/amd64). TestRequestShape: every kind of body etcd sends, and a
// stream; every field by reflection, so a new field of Request fails the test. TestSendLeavesRequest: Client.Do and
// RoundTrip while another goroutine keeps reading the whole struct, so that a write would be a race.
//
// Decision (2026-12-28, after the independent review's counterexample). What a request sends is one fact over its
// Method, URL, Host, Body, GetBody and ContentLength together (http.reqSaysRaw), given by NewRequest only: a struct the
// program builds from the parts of NewRequest's results has it for no other method and no mixture.
//
// Evidence: measured. TestEmptyMethodIsGet: a copy with Method "" reaches the server as GET. TestMixedRequest: one
// request's method, URL and host with another's body is a request of its own, which neither NewRequest call described.
// TestGetContext: the context Client.Get's request has when *http.Transport reads it.

import (
	"bytes"
	"context"
	"io"
	"net/http"
	"net/http/httptest"
	"net/url"
	"reflect"
	"strings"
	"testing"
	"time"
)

type streamBody struct{ r io.Reader }

func (s streamBody) Read(p []byte) (int, error) { return s.r.Read(p) }

// set are the fields reqShape leaves open; Method and the protocol fields are checked by value.
var set = map[string]bool{"URL": true, "Header": true, "Body": true, "Host": true, "ctx": true, "GetBody": true,
	"ContentLength": true, "Method": true, "Proto": true, "ProtoMajor": true, "ProtoMinor": true}

func bodies() map[string]func() io.Reader {
	return map[string]func() io.Reader{
		"nil":          func() io.Reader { return nil },
		"empty buffer": func() io.Reader { return bytes.NewBuffer(nil) },
		"buffer":       func() io.Reader { return bytes.NewBuffer([]byte("abc")) },
		"empty reader": func() io.Reader { return bytes.NewReader(nil) },
		"reader":       func() io.Reader { return bytes.NewReader([]byte("abc")) },
		"stream":       func() io.Reader { return streamBody{strings.NewReader("abc")} },
		"closer":       func() io.Reader { return io.NopCloser(streamBody{strings.NewReader("abc")}) },
	}
}

func checkShape(t *testing.T, r *http.Request, meth string) {
	t.Helper()
	if r.Method != meth || r.Proto != "HTTP/1.1" || r.ProtoMajor != 1 || r.ProtoMinor != 1 {
		t.Errorf("%s %s %d.%d", r.Method, r.Proto, r.ProtoMajor, r.ProtoMinor)
	}
	v := reflect.ValueOf(r).Elem()
	for i := 0; i < v.NumField(); i++ {
		if n := v.Type().Field(i).Name; !set[n] && !v.Field(i).IsZero() {
			t.Errorf("field %s is not zero", n)
		}
	}
}

func TestRequestShape(t *testing.T) {
	for name, mk := range bodies() {
		for _, meth := range []string{"GET", "POST"} {
			for _, p := range append([]string{"//a", "/a?b#c%41", "/\x01"}, paths...) {
				r, err := http.NewRequest(meth, (&url.URL{Scheme: "http", Host: "h-1.x:80", Path: p}).String(), mk())
				if err != nil {
					t.Fatalf("%s %q: %v", name, p, err)
				}
				checkShape(t, r, meth)
				checkShape(t, r.WithContext(context.TODO()), meth)
			}
		}
	}
}

// arrival is what a handler saw of a request.
type arrival struct{ method, host, path, body string }

func sendTo(t *testing.T, build func(host string) *http.Request) (string, arrival) {
	t.Helper()
	got := make(chan arrival, 1)
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		b, _ := io.ReadAll(r.Body)
		got <- arrival{r.Method, r.Host, r.URL.Path, string(b)}
	}))
	defer srv.Close()
	host := strings.TrimPrefix(srv.URL, "http://")
	resp, err := http.DefaultTransport.RoundTrip(build(host))
	if err != nil {
		t.Fatal(err)
	}
	resp.Body.Close()
	return host, <-got
}

func newReq(t *testing.T, meth, host, path, body string) *http.Request {
	t.Helper()
	var rd io.Reader
	if body != "" {
		rd = bytes.NewReader([]byte(body))
	}
	r, err := http.NewRequest(meth, "http://"+host+path, rd)
	if err != nil {
		t.Fatal(err)
	}
	return r
}

func TestEmptyMethodIsGet(t *testing.T) {
	host, got := sendTo(t, func(host string) *http.Request {
		r := *newReq(t, "POST", host, "/a", "")
		r.Method = ""
		return &r
	})
	if want := (arrival{"GET", host, "/a", ""}); got != want {
		t.Errorf("the server saw %+v, want %+v", got, want)
	}
	// NewRequest itself never leaves the method empty
	if m := newReq(t, "", "h", "/", "").Method; m != "GET" {
		t.Errorf("NewRequest(\"\") has Method %q", m)
	}
}

func TestMixedRequest(t *testing.T) {
	host, got := sendTo(t, func(host string) *http.Request {
		a, b := newReq(t, "GET", host, "/a", ""), newReq(t, "POST", host, "/b", "body of b")
		r := *a
		r.Body, r.GetBody, r.ContentLength = b.Body, b.GetBody, b.ContentLength
		return &r
	})
	if want := (arrival{"GET", host, "/a", "body of b"}); got != want {
		t.Errorf("the server saw %+v, want %+v", got, want)
	}
}

func TestGetContext(t *testing.T) {
	srv := httptest.NewServer(http.HandlerFunc(func(http.ResponseWriter, *http.Request) {}))
	defer srv.Close()
	for tmo, want := range map[time.Duration]string{0: "context.backgroundCtx", time.Minute: "*context.timerCtx"} {
		var got string
		tr := &http.Transport{Proxy: func(r *http.Request) (*url.URL, error) {
			got = reflect.TypeOf(r.Context()).String()
			return nil, nil
		}}
		resp, err := (&http.Client{Transport: tr, Timeout: tmo}).Get(srv.URL)
		if err != nil {
			t.Fatal(err)
		}
		resp.Body.Close()
		tr.CloseIdleConnections()
		if got != want {
			t.Errorf("Timeout %v: the transport's request has a %s, want %s", tmo, got, want)
		}
	}
}

// readAll is called with a copy of the whole struct; not inlined, so the copy reads every field.
//
//go:noinline
func readAll(r http.Request) *http.Response { return r.Response }

func TestSendLeavesRequest(t *testing.T) {
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if r.URL.Path == "/early" {
			w.WriteHeader(http.StatusTeapot)
			return
		}
		io.Copy(w, r.Body)
	}))
	defer srv.Close()
	host := strings.TrimPrefix(srv.URL, "http://")
	for name, mk := range bodies() {
		for _, h := range []string{host, "127.0.0.1:1"} {
			for _, p := range []string{"/echo", "/early"} {
				for _, tmo := range []time.Duration{0, time.Minute} {
					for _, viaDo := range []bool{true, false} {
						r0, err := http.NewRequest("POST", (&url.URL{Scheme: "http", Host: h, Path: p}).String(), mk())
						if err != nil {
							t.Fatal(err)
						}
						ctx, cancel := context.WithCancel(context.Background())
						r := r0.WithContext(ctx)
						r.Cancel = ctx.Done()
						before := *r
						stop, done := make(chan struct{}), make(chan struct{})
						go func() {
							defer close(done)
							for {
								select {
								case <-stop:
									return
								default:
									readAll(*r)
								}
							}
						}()
						var resp *http.Response
						if viaDo {
							resp, err = (&http.Client{Timeout: tmo}).Do(r)
						} else {
							resp, err = http.DefaultTransport.RoundTrip(r)
						}
						if err == nil {
							io.Copy(io.Discard, resp.Body)
							resp.Body.Close()
						}
						cancel()
						close(stop)
						<-done
						a, b := reflect.ValueOf(before), reflect.ValueOf(r).Elem()
						for i := 0; i < a.NumField(); i++ {
							if a.Type().Field(i).Name == "GetBody" {
								if a.Field(i).Pointer() != b.Field(i).Pointer() {
									t.Errorf("%s: GetBody changed", name)
								}
							} else if f := a.Type().Field(i); f.IsExported() && !reflect.DeepEqual(a.Field(i).Interface(), b.Field(i).Interface()) {
								t.Errorf("%s: field %s changed", name, f.Name)
							}
						}
					}
				}
			}
		}
	}
}

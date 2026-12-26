// When promhttp.Handler() panics (client_golang v1.24.1): the evidence for the precondition of the axiom promhttp.Handler.implOk, `embed.metricsRights`
// (notes/axiom-review/promhttp-handler.md). Each case runs in a process of its own, as the default registry is global.
package promhttphandler_test

import (
	"errors"
	"fmt"
	"io"
	"net/http"
	"net/http/httptest"
	"os"
	"os/exec"
	"reflect"
	"strings"
	"sync"
	"testing"

	"github.com/cespare/xxhash/v2"
	"github.com/prometheus/client_golang/prometheus"
	"github.com/prometheus/client_golang/prometheus/promhttp"
)

const req, infl = "promhttp_metric_handler_requests_total", "promhttp_metric_handler_requests_in_flight"

type custom struct{ d []*prometheus.Desc }

func (c custom) Describe(ch chan<- *prometheus.Desc) {
	for _, d := range c.d {
		ch <- d
	}
}
func (c custom) Collect(chan<- prometheus.Metric) {}

type badReg struct{ prometheus.Registerer }

func (badReg) Register(prometheus.Collector) error { return errors.New("no") }

func ctr(n, h string, l ...string) *prometheus.CounterVec {
	return prometheus.NewCounterVec(prometheus.CounterOpts{Name: n, Help: h}, l)
}

const rhelp = "Total number of scrapes by HTTP status code."

func handler() http.Handler {
	h := promhttp.Handler()
	if h == nil {
		panic("nil handler")
	}
	f, ok := h.(http.HandlerFunc)
	if !ok || f == nil {
		panic(fmt.Sprintf("%T", h))
	}
	http.NewServeMux().Handle("/metrics", h)
	return h
}

var cases = []struct {
	name string
	bad  bool // Handler() is expected to panic
	f    func()
}{
	{"fresh", false, func() {}},
	{"second call", false, func() { handler() }},
	{"other metrics, colliding prefixes", false, func() {
		prometheus.MustRegister(ctr("promhttp_metric_handler_errors_total", "x", "z"), ctr(req+"x", "h"))
	}},
	{"same name, other help", true, func() { prometheus.MustRegister(ctr(req, "x", "code")) }},
	{"same name, other labels", true, func() { prometheus.MustRegister(ctr(req, rhelp, "kode")) }},
	{"gauge name, other help", true, func() { prometheus.MustRegister(prometheus.NewGauge(prometheus.GaugeOpts{Name: infl, Help: "x"})) }},
	{"const labels: other ID, same name", true, func() {
		prometheus.MustRegister(prometheus.NewCounter(prometheus.CounterOpts{Name: req, Help: "x", ConstLabels: prometheus.Labels{"a": "b"}}))
	}},
	{"equal descriptor, not a *CounterVec", true, func() {
		prometheus.MustRegister(custom{[]*prometheus.Desc{prometheus.NewDesc(req, rhelp, []string{"code"}, nil)}})
	}},
	{"equal descriptor, not a Gauge", true, func() {
		prometheus.MustRegister(custom{[]*prometheus.Desc{prometheus.NewDesc(infl, "Current number of scrapes being served.", nil, nil)}})
	}},
	{"collector of two, one ours", true, func() {
		prometheus.MustRegister(custom{[]*prometheus.Desc{prometheus.NewDesc(req, rhelp, []string{"code"}, nil), prometheus.NewDesc("q", "q", nil, nil)}})
	}},
	{"registered then unregistered", true, func() {
		c := ctr(req, "x", "code")
		prometheus.MustRegister(c)
		if !prometheus.Unregister(c) {
			panic("unreg")
		}
	}},
	{"unchecked collector", false, func() { prometheus.MustRegister(custom{}) }},
	{"DefaultRegisterer nil", true, func() { prometheus.DefaultRegisterer = nil }},
	{"DefaultRegisterer refuses", true, func() { prometheus.DefaultRegisterer = badReg{} }},
	{"DefaultRegisterer new registry", false, func() { prometheus.DefaultRegisterer = prometheus.NewRegistry() }},
	{"DefaultGatherer nil", false, func() { prometheus.DefaultGatherer = nil }},
	{"DefaultRegisterer wrapped", false, func() {
		prometheus.DefaultRegisterer = prometheus.WrapRegistererWithPrefix("p_", prometheus.DefaultRegisterer)
	}},
	{"64 concurrent calls, with other registrations", false, func() {
		var wg sync.WaitGroup
		for i := range 64 {
			wg.Add(2)
			go func() { defer wg.Done(); handler() }()
			go func() { defer wg.Done(); prometheus.MustRegister(ctr(fmt.Sprint("m", i), "h")) }()
		}
		wg.Wait()
	}},
}

func TestMain(m *testing.M) {
	if n := os.Getenv("CASE"); n != "" {
		for _, c := range cases {
			if c.name == n {
				func() {
					defer func() {
						if r := recover(); r != nil {
							fmt.Println("SETUP PANIC", r)
							os.Exit(3)
						}
					}()
					c.f()
				}()
				defer func() {
					if r := recover(); r != nil {
						fmt.Println("PANIC", r)
						os.Exit(2)
					}
				}()
				handler()
				fmt.Println("ok")
				os.Exit(0)
			}
		}
	}
	os.Exit(m.Run())
}

func TestCases(t *testing.T) {
	for _, c := range cases {
		cmd := exec.Command(os.Args[0])
		cmd.Env = append(os.Environ(), "CASE="+c.name)
		out, _ := cmd.CombinedOutput()
		code := cmd.ProcessState.ExitCode()
		want := 0
		if c.bad {
			want = 2
		}
		s, _, _ := strings.Cut(string(out), "\n")
		t.Logf("%-46s exit=%d %.110s", c.name, code, s)
		if code != want {
			t.Errorf("%s: exit %d, want %d: %s", c.name, code, want, out)
		}
	}
}

// the IDs Handler registers in the real default registry: exactly descId of the two names
func TestIDs(t *testing.T) {
	ids := func() map[uint64]bool {
		r := map[uint64]bool{}
		v := reflect.ValueOf(prometheus.DefaultRegisterer).Elem()
		for _, f := range []string{"descIDs", "collectorsByID"} {
			for _, k := range v.FieldByName(f).MapKeys() {
				r[k.Uint()] = true
			}
		}
		return r
	}
	a := ids()
	h := handler()
	b := ids()
	n := 0
	for k := range b {
		if !a[k] {
			n++
			t.Log("new key", k)
		}
	}
	for _, s := range []string{req, infl} {
		k := xxhash.Sum64String(s + "\xff")
		t.Log(s, k)
		if a[k] || !b[k] {
			t.Error("descId", s)
		}
	}
	if n != 2 {
		t.Errorf("%d new keys", n)
	}
	// serving, not claimed by the axiom
	var wg sync.WaitGroup
	for range 200 {
		wg.Add(1)
		go func() {
			defer wg.Done()
			w := httptest.NewRecorder()
			h.ServeHTTP(w, httptest.NewRequest("GET", "/metrics", nil))
			b, _ := io.ReadAll(w.Body)
			if w.Code != 200 || !strings.Contains(string(b), req) {
				t.Error(w.Code)
			}
		}()
	}
	wg.Wait()
	func() { defer func() { t.Log("h == h:", recover()) }(); g := h; t.Log(h == g) }()
}

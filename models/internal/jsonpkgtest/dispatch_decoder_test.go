package jsonpkgtest

import (
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"reflect"
	"strings"
	"testing"

	"models.lab/internal/stuck"
	"models.lab/jsoncodec"
)

// No codec is registered in this process. Compare each observable call
// with Go 1.27.3, including read-ahead and the call after an error.
type decoderReader struct {
	s     string
	chunk int
	end   error
	calls []string
}

func (r *decoderReader) Read(p []byte) (int, error) {
	n := min(len(r.s), r.chunk, len(p))
	r.calls = append(r.calls, fmt.Sprintf("%d/%d", len(p), n))
	if n == 0 {
		return 0, r.end
	}
	copy(p, r.s[:n])
	r.s = r.s[n:]
	return n, nil
}

func TestDispatchDecoder(t *testing.T) {
	boom := errors.New("reader error")
	const next = `{"id":7}`
	var log strings.Builder
	for _, tc := range []struct {
		name, data string
		chunk      int
		end        error
		nilTarget  bool
	}{
		{"multiple", " \n" + next + next, 100, io.EOF, false},
		{"split", next, 1, io.EOF, false},
		{"grow", strings.Repeat(" ", 129) + next, 100, io.EOF, false},
		{"field error", `{"id":"bad"}` + next, 100, io.EOF, false},
		{"syntax", "!" + next, 100, io.EOF, false},
		{"number", "[1", 100, io.EOF, false},
		{"read error", "{", 100, boom, false},
		{"typed nil", next + next, 100, io.EOF, true},
		{"typed nil truncated", "{", 100, io.EOF, true},
		{"typed nil empty", "", 100, io.EOF, true},
		{"typed nil reader error", "", 100, boom, true},
	} {
		r := &decoderReader{s: tc.data, chunk: tc.chunk, end: tc.end}
		d := json.NewDecoder(r)
		var v Rec
		for i := 0; i < 3; i++ {
			target := &v
			if i == 0 && tc.nilTarget {
				target = nil
			}
			err := d.Decode(target)
			status := "other error"
			switch err {
			case nil:
				status = "ok"
			case boom:
				status = "reader error"
			case io.EOF:
				status = "EOF"
			case io.ErrUnexpectedEOF:
				status = "unexpected EOF"
			}
			rest, e := io.ReadAll(d.Buffered())
			if e != nil {
				t.Fatal(e)
			}
			fmt.Fprintf(&log, "%s %d: %s id=%d offset=%d buffered=%q reads=%v\n", tc.name, i, status, v.ID, d.InputOffset(), rest, r.calls)
			r.calls = nil
		}
	}
	const file = "testdata/decoder.golden"
	if *updateElems {
		if modelBuild {
			t.Fatal("update with the real build only")
		}
		if err := os.WriteFile(file, []byte(log.String()), 0644); err != nil {
			t.Fatal(err)
		}
		return
	}
	want, err := os.ReadFile(file)
	if err != nil {
		t.Fatal(err)
	}
	if log.String() != string(want) {
		t.Errorf("got\n%swant\n%s", log.String(), want)
	}
}

// The generated methods of Rec can reach a different type by promotion.
// A nil embedded pointer must not turn scanning into a recoverable panic.
func TestDispatchDecoderUnsupported(t *testing.T) {
	type indirect struct{ *Wrap }
	type byValue struct{ *Rec }
	for _, v := range []any{nil, new(int), &Wrap{}, &indirect{}, byValue{}} {
		for _, s := range []string{"", "!", "{}"} {
			var err error
			o, p := stuck.Run(func() { err = json.NewDecoder(strings.NewReader(s)).Decode(v) })
			if modelBuild {
				if o != stuck.Stuck {
					t.Errorf("model %T %q: %v %v %v, want stuck", v, s, o, p, err)
				}
			} else if o != stuck.Returned || (s == "" && err != io.EOF) {
				t.Errorf("real %T %q: %v %v %v", v, s, o, p, err)
			}
		}
	}
}

// Calling the promoted scanner directly on a nil *Wrap panics in its
// generated forwarding wrapper. Real Decode does not make that call.
// It reads the input first, even for a typed nil pointer.
func TestDispatchDecoderPromotedScanner(t *testing.T) {
	var w *Wrap
	if modelBuild {
		// The generated method names are reserved for the model. Identify
		// the promoted scanner by its unique signature on *Wrap.
		type scanner = func(*Wrap, []byte, bool) (uint64, uint64)
		var scan scanner
		typ := reflect.TypeFor[*Wrap]()
		for i := range typ.NumMethod() {
			if f, ok := typ.Method(i).Func.Interface().(scanner); ok {
				if scan != nil {
					t.Fatal("ambiguous promoted scanner")
				}
				scan = f
			}
		}
		if scan == nil {
			t.Fatal("missing promoted scanner")
		}
		// Call the same method on both receivers. Only the second can panic.
		b := []byte("{}")
		if status, n := scan(&Wrap{}, b, false); status != jsoncodec.Done || n != 2 {
			t.Fatalf("promoted scanner on non-nil wrapper: got (%d, %d)", status, n)
		}
		if o, _ := stuck.Run(func() { scan(w, b, false) }); o != stuck.Panicked {
			t.Fatalf("unguarded promoted scanner: %v, want panic", o)
		}
	}
	for _, data := range []string{"", "{}", "!"} {
		r := &decoderReader{s: data, chunk: 64, end: io.EOF}
		var err error
		o, p := stuck.Run(func() { err = json.NewDecoder(r).Decode(w) })
		if modelBuild {
			if o != stuck.Stuck || len(r.calls) != 0 {
				t.Errorf("model %q: %v %v reads=%v, want stuck before Read", data, o, p, r.calls)
			}
		} else if o != stuck.Returned || err == nil || (err == io.EOF) != (data == "") || len(r.calls) == 0 {
			t.Errorf("real %q: %v %v err=%v reads=%v", data, o, p, err, r.calls)
		}
	}
}

// The scanner guard must never intercept a panic from the reader.
type panicReader struct{}

func (panicReader) Read([]byte) (int, error) { panic("reader panic") }

func TestDispatchDecoderReaderPanic(t *testing.T) {
	o, p := stuck.Run(func() { _ = json.NewDecoder(panicReader{}).Decode(&Rec{}) })
	if o != stuck.Panicked || p != "reader panic" {
		t.Fatalf("reader panic: %v %v", o, p)
	}
}

// A promoted UnmarshalJSON has a different failure point from the
// model-only scanner. Go must frame a value before it calls that method.
// The forwarding wrapper then dereferences a nil embedded pointer.
type valueDecoder struct{}

func (valueDecoder) UnmarshalJSON([]byte) error { return nil }

func TestDispatchDecoderPromotedUnmarshal(t *testing.T) {
	type promoted struct {
		Rec
		*valueDecoder
	}
	for _, data := range []string{"", "!", "{}", "null"} {
		r := &decoderReader{s: data, chunk: 64, end: io.EOF}
		var err error
		o, p := stuck.Run(func() { err = json.NewDecoder(r).Decode(&promoted{}) })
		if modelBuild {
			if o != stuck.Stuck || len(r.calls) != 0 {
				t.Errorf("model %q: %v %v reads=%v, want stuck before Read", data, o, p, r.calls)
			}
			continue
		}
		want := stuck.Panicked
		if data == "" || data == "!" {
			want = stuck.Returned
			if err == nil || (err == io.EOF) != (data == "") {
				t.Errorf("real %q: unexpected error %v", data, err)
			}
		}
		if o != want || len(r.calls) == 0 {
			t.Errorf("real %q: %v %v reads=%v, want %v after Read", data, o, p, r.calls, want)
		}
	}
}

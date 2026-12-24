package jsonpkgtest

import (
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"strings"
	"testing"

	"models.lab/internal/stuck"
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
	for _, v := range []any{nil, new(int), (*Wrap)(nil), &Wrap{}, &indirect{}, byValue{}} {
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

// The scanner guard must never intercept a panic from the reader.
type panicReader struct{}

func (panicReader) Read([]byte) (int, error) { panic("reader panic") }

func TestDispatchDecoderReaderPanic(t *testing.T) {
	o, p := stuck.Run(func() { _ = json.NewDecoder(panicReader{}).Decode(&Rec{}) })
	if o != stuck.Panicked || p != "reader panic" {
		t.Fatalf("reader panic: %v %v", o, p)
	}
}

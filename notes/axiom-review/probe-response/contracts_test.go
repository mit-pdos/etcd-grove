package probe_test

import (
	"bytes"
	"testing"
	"time"
)

// Exercise the helpers through their exported callers. The proof needs
// the bytes produced even for dates that the strict year check rejects.
func TestFormatterShape(t *testing.T) {
	for _, offset := range []int{-24 * 3600, -19800, 0, 1, 19800, 24 * 3600} {
		loc := time.FixedZone("test", offset)
		for _, year := range []int{-1, 0, 9999, 10000} {
			for _, ns := range []int{0, 123456789} {
				ts := time.Date(year, 12, 31, 23, 59, 59, ns, loc)
				b := ts.AppendFormat([]byte{'"'}, time.RFC3339Nano)
				if len(b) < 21 || b[0] != '"' || len(bytes.Trim(b[1:], "0123456789+-.TZ:")) != 0 {
					t.Fatalf("unexpected formatter bytes %q", b)
				}
				got, err := ts.MarshalJSON()
				if year < 0 || year > 9999 || offset <= -86400 || offset >= 86400 {
					if err == nil {
						t.Fatalf("accepted out-of-range date or zone %q", b)
					}
				} else if err != nil || !bytes.Equal(got, append(b, '"')) {
					t.Fatalf("MarshalJSON for %q returned %q, %v", b, got, err)
				}
			}
		}
	}
}

func TestParseFallback(t *testing.T) {
	for _, s := range []string{
		"2000-01-01T00:00:00Z", "2000-01-01T00:00:00.123456789+05:30",
		"2000-01-01T1:00:00Z", "2000-01-01T00:00:00,25Z",
		"", "2000-02-30T00:00:00Z", "2000-01-01T00:00:00Zextra", "\x00\xff",
	} {
		raw := []byte(s)
		var ts time.Time
		err := ts.UnmarshalText(raw)
		if string(raw) != s {
			t.Fatalf("UnmarshalText changed %q to %q", s, raw)
		}
		_, fallback := time.Parse(time.RFC3339, s)
		if (fallback == nil) != (err == nil) {
			t.Fatalf("parser disagreement for %q, %v vs %v", s, fallback, err)
		}
		for _, e := range []error{err, fallback} {
			if e == nil {
				continue
			}
			pe, ok := e.(*time.ParseError)
			if !ok || pe == nil || pe.Error() != pe.Error() {
				t.Fatalf("unexpected parse error for %q of type %T", s, e)
			}
		}
	}
}

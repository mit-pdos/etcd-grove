package parseduration

import (
	"testing"
	"time"
)

func TestParseDurationSumWraps(t *testing.T) {
	const half = "9223372036854775808ns" // 2^63 ns
	for _, s := range []string{half + half, "-" + half + half, half + half + "5s"} {
		if d, err := time.ParseDuration(s); err == nil {
			t.Errorf("ParseDuration(%q) = %v, nil; want an error", s, d)
		}
	}
}

package collector

import (
	"bufio"
	"compress/gzip"
	"os"
	"path/filepath"
	"testing"
)

// TestReplaySteps runs the Steps verifier over the gzipped streams in $ANT_REPLAY (a directory).
func TestReplaySteps(t *testing.T) {
	dir := os.Getenv("ANT_REPLAY")
	if dir == "" {
		t.Skip("set ANT_REPLAY to a directory of *.ndjson.gz streams")
	}
	files, _ := filepath.Glob(filepath.Join(dir, "*.ndjson.gz"))
	for _, f := range files {
		r, err := os.Open(f)
		if err != nil {
			t.Fatal(err)
		}
		z, err := gzip.NewReader(r)
		if err != nil {
			t.Fatal(err)
		}
		v := NewSteps()
		sc := bufio.NewScanner(z)
		sc.Buffer(make([]byte, 1<<20), 1<<26)
		n := 0
		for sc.Scan() {
			n++
			if ok, msg := v.Line(sc.Bytes()); !ok {
				t.Errorf("%s: %s", filepath.Base(f), msg)
				break
			}
		}
		r.Close()
		t.Logf("%s: %d lines", filepath.Base(f), n)
	}
}

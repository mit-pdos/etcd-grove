//go:build netmodel && !goose

package jsonpkgtest

// READS (models/json/jsongen_core.py): where a value has an address, the generated methods read only
// the fields encoding/json encodes, through that address, never a copy of the whole struct. Run with
// -race (etc/gates.sh): a writer stores the unexported fields (`hidden`, which neither encoder reads)
// of values that readers marshal concurrently, through a pointer argument (the generated pointer method), a
// pointee (Batch.Ptr), slice elements (Batch.Recs) and an embedded struct (Ctx.Rec). The real
// encoding/json is checked alongside: the same program is race-free with it. Before READS, the
// generated code copied `*x`, `*v` and `range` elements whole and the race detector reported the
// copy's read of `hidden` (mit-pdos/etcd-grove#50 7369398789: protobuf's `sizeCache`/`state`).

import (
	"bytes"
	json "encoding/json"
	"sync"
	"testing"
)

func TestJSONReadsOnlyEncodedFields(t *testing.T) {
	r := &Rec{ID: 1, Attrs: Attrs{URLs: []string{"u"}}, Name: "r", Next: &Attrs{Learner: true}}
	c := &Ctx{Rec: Rec{ID: 2, Name: "c"}, Promote: true}
	b := &Batch{Recs: []Rec{{ID: 3, Name: "x"}, {ID: 4, Next: &Attrs{}}}, Ptr: &Rec{ID: 5}}
	vals := []any{r, c, b}
	want := make([][]byte, len(vals))
	for k, v := range vals {
		w, err := json.Marshal(v)
		if err != nil {
			t.Fatal(err)
		}
		want[k] = w
	}
	stop := make(chan struct{})
	var wg sync.WaitGroup
	wg.Add(1)
	go func() {
		defer wg.Done()
		for n := 0; ; n++ {
			select {
			case <-stop:
				return
			default:
			}
			r.hidden = n
			c.hidden = n
			b.Recs[0].hidden = n
			b.Recs[1].hidden = n
			b.Ptr.hidden = n
		}
	}()
	for n := 0; n < 200; n++ {
		for k, v := range vals {
			got, err := jsonMarshal(v)
			if err != nil || !bytes.Equal(got, want[k]) {
				t.Errorf("generated Marshal(%T) = %q, %v; want %q", v, got, err, want[k])
			}
			rj, err := json.Marshal(v)
			if err != nil || !bytes.Equal(rj, want[k]) {
				t.Errorf("encoding/json Marshal(%T) = %q, %v; want %q", v, rj, err, want[k])
			}
		}
	}
	close(stop)
	wg.Wait()
}

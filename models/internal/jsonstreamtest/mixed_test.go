package jsonstreamtest

import (
	"encoding/json"
	"io"
	"strings"
	"testing"

	"models.lab/internal/jsonpkgtest"
	"models.lab/internal/jsonvsr/events"
	"models.lab/internal/stuck"
)

// Both destinations use the registered scanner. Only Request uses the
// registered decoder. Rec has its own generated methods in the model,
// including when the previous Decode already buffered the input.
func TestMixedDestinations(t *testing.T) {
	d := json.NewDecoder(strings.NewReader(`{"id":1}{"id":"2"}{"id":3}`))
	var r jsonpkgtest.Rec
	var q events.Request
	if err := d.Decode(&r); err != nil || r.ID != 1 {
		t.Fatalf("first record: %+v, %v", r, err)
	}
	if err := d.Decode(&q); err != nil || q.ID != 2 {
		t.Fatalf("registered destination: %+v, %v", q, err)
	}
	if err := d.Decode(&r); err != nil || r.ID != 3 {
		t.Fatalf("last record: %+v, %v", r, err)
	}
	if err := d.Decode(&q); err != io.EOF {
		t.Fatalf("end: %v", err)
	}
}

// Wrap exposes a promoted scanner that would get stuck if called on a
// nil receiver. The registered scanner can reach EOF before unmarshaling.
func TestDispatchDecoderRegisteredFirst(t *testing.T) {
	var err error
	o, p := stuck.Run(func() {
		err = json.NewDecoder(strings.NewReader("")).Decode((*jsonpkgtest.Wrap)(nil))
	})
	if o != stuck.Returned || err != io.EOF {
		t.Fatalf("registered scanner: %v %v %v, want EOF", o, p, err)
	}
}

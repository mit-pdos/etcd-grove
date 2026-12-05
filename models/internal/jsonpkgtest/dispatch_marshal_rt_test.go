package jsonpkgtest

import (
	"bytes"
	"encoding/json"
	"fmt"
	"math/rand"
	"os"
	"strings"
	"testing"

	"models.lab/internal/stuck"
)

// The marshal route's output read back through the decode route (the owner's review of #85 M1,
// notes/axiom-review/json-marshal-elems-owner.md): Encode of a []*Member, then Unmarshal of the bytes
// written (trailing newline included, as a peer's io.ReadAll gets them) into a nil []*Member. Run in
// both builds (internal/jsonstreamtest/run.sh runs TestDispatch* in both): neither half is stuck, the
// decode succeeds, and the decoded slice encodes to the same bytes (every element read back as written:
// nil elements as nil, `null` peer URLs as nil, `[]` as empty). REVIEW_OUT=FILE writes the transcript,
// to diff the two builds' (identical at 02dccb9b2b).

func showMembers(ms []*Member) string {
	if ms == nil {
		return "nil"
	}
	var b strings.Builder
	b.WriteString("[")
	for i, m := range ms {
		if i > 0 {
			b.WriteString(" ")
		}
		if m == nil {
			b.WriteString("<nil>")
			continue
		}
		fmt.Fprintf(&b, "{%d %q(nil=%v) %v %q %q(nil=%v)}", m.ID, m.PeerURLs, m.PeerURLs == nil,
			m.IsLearner, m.Name, m.ClientURLs, m.ClientURLs == nil)
	}
	b.WriteString("]")
	return b.String()
}

func TestDispatchReviewRoundTrip(t *testing.T) {
	var out []string
	r := rand.New(rand.NewSource(1205))
	for k := 0; k < 300; k++ {
		var ms []*Member
		switch r.Intn(8) {
		case 0:
		case 1:
			ms = []*Member{}
		default:
			ms = make([]*Member, 1+r.Intn(5))
			for i := range ms {
				ms[i] = randMember(r)
			}
		}
		var buf bytes.Buffer
		var eerr error
		o, p := stuck.Run(func() { eerr = json.NewEncoder(&buf).Encode(ms) })
		if o != stuck.Returned {
			t.Errorf("case %d Encode: %v %v", k, o, p)
			continue
		}
		var got []*Member
		var uerr error
		o, p = stuck.Run(func() { uerr = json.Unmarshal(buf.Bytes(), &got) })
		if o != stuck.Returned {
			t.Errorf("case %d Unmarshal of %q: %v %v", k, buf.String(), o, p)
			continue
		}
		var again bytes.Buffer
		o, p = stuck.Run(func() { eerr = json.NewEncoder(&again).Encode(got) })
		if o != stuck.Returned || eerr != nil || uerr != nil || again.String() != buf.String() {
			t.Errorf("case %d: %q decoded to %s, re-encoded %v %v %v %q", k, buf.String(), showMembers(got), o, p, eerr, again.String())
		}
		out = append(out, fmt.Sprintf("%d: enc %v %q | dec %v %s", k, eerr != nil, buf.String(), uerr != nil, showMembers(got)))
	}
	if f := os.Getenv("REVIEW_OUT"); f != "" {
		os.WriteFile(f, []byte(strings.Join(out, "\n")+"\n"), 0o644)
	}
}

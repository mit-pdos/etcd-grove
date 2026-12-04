// A transcription of the Lean functions JsonScan.scanL, encoding.json.arrElems and
// membership.memRunT (JsonDecMemberT.lean at i85-boottrust 936dc42e8a), run on Go's
// json.Encoder output of []*Member with random contents.
//
// The evidence for raftProto's `/members` clause `membersElemsOk` (P1 of #85): every element of etcd's members
// handler's body (`json.NewEncoder(w).Encode(cluster.Members())`) is `memValid`, and none, nor any element of any
// prefix, gets the model's decoder stuck. From the independent review rev-p1 (2026-12-04);
// notes/axiom-review/raftproto-members-elemsok.md. Run: GOTOOLCHAIN=go1.27.3 go test ./axiomcx/membersnostuck/
package membersnostuck

import (
	"bytes"
	"encoding/json"
	"math/rand"
	"strings"
	"testing"
	"unicode/utf8"
)

func spB(c byte) bool   { return c == 32 || c == 9 || c == 10 || c == 13 }
func isDig(c byte) bool { return c >= 48 && c <= 57 }
func isHexB(c byte) bool {
	return isDig(c) || (c >= 97 && c <= 102) || (c >= 65 && c <= 70)
}
func escB(e byte) bool { return strings.IndexByte("\"\\/bfnrt", e) >= 0 }

// strL: status, index
func strL(cs []byte, j int) (int, int) {
	for {
		if len(cs) == 0 {
			return 1, j
		}
		c := cs[0]
		if c == 34 {
			return 0, j + 1
		} else if c < 32 {
			return 2, j
		} else if c == 92 {
			if len(cs) < 2 {
				return 1, j
			}
			e := cs[1]
			if e == 117 {
				r := cs[2:]
				for k := 0; k < 4; k++ {
					if len(r) == 0 {
						return 1, j + 2 + k
					}
					if !isHexB(r[0]) {
						return 2, j + 2 + k
					}
					r = r[1:]
				}
				cs = r
				j += 6
			} else if escB(e) {
				cs = cs[2:]
				j += 2
			} else {
				return 2, j
			}
		} else {
			cs = cs[1:]
			j++
		}
	}
}

func digitsL(cs []byte, j int) (int, []byte) {
	for len(cs) > 0 && isDig(cs[0]) {
		cs = cs[1:]
		j++
	}
	return j, cs
}
func endS(eof bool, j int) (int, int) {
	if eof {
		return 0, j
	}
	return 1, j
}
func expL(cs []byte, j int, eof bool) (int, int) {
	if len(cs) == 0 {
		return endS(eof, j)
	}
	c, r := cs[0], cs[1:]
	if c == 101 || c == 69 {
		var p1 int
		var p2 []byte
		if len(r) > 0 {
			if r[0] == 43 || r[0] == 45 {
				p1, p2 = j+2, r[1:]
			} else {
				p1, p2 = j+1, r
			}
		} else {
			p1, p2 = j+1, nil
		}
		if len(p2) == 0 {
			return 1, p1
		}
		if !isDig(p2[0]) {
			return 2, p1
		}
		q1, q2 := digitsL(p2, p1)
		if len(q2) == 0 {
			return endS(eof, q1)
		}
		return 0, q1
	}
	return 0, j
}
func fracL(cs []byte, j int, eof bool) (int, int) {
	if len(cs) == 0 {
		return endS(eof, j)
	}
	c, r := cs[0], cs[1:]
	if c == 46 {
		if len(r) == 0 {
			return 1, j + 1
		}
		if !isDig(r[0]) {
			return 2, j + 1
		}
		q1, q2 := digitsL(r, j+1)
		if len(q2) == 0 {
			return endS(eof, q1)
		}
		return expL(q2, q1, eof)
	}
	return expL(cs, j, eof)
}
func intL(cs []byte, j int, eof bool) (int, int) {
	var p1 int
	var p2 []byte
	if len(cs) > 0 {
		if cs[0] == 48 {
			p1, p2 = j+1, cs[1:]
		} else {
			p1, p2 = digitsL(cs, j)
		}
	} else {
		p1, p2 = j, nil
	}
	if len(p2) == 0 {
		return endS(eof, p1)
	}
	return fracL(p2, p1, eof)
}
func numL(cs []byte, i int, eof bool) (int, int) {
	if len(cs) == 0 {
		return 2, i
	}
	if cs[0] == 45 {
		r := cs[1:]
		if len(r) == 0 {
			return 1, i + 1
		}
		if !isDig(r[0]) {
			return 2, i + 1
		}
		return intL(r, i+1, eof)
	}
	return intL(cs, i, eof)
}
func litL(cs []byte, j int, lit string) (int, int) {
	for k := 0; k < len(lit); k++ {
		if len(cs) == 0 {
			return 1, j
		}
		if cs[0] != lit[k] {
			return 2, j
		}
		cs = cs[1:]
		j++
	}
	return 0, j
}
func scalarL(cs []byte, i int, eof bool) (int, int) {
	if len(cs) == 0 {
		return 2, i
	}
	c := cs[0]
	switch {
	case c == 34:
		return strL(cs[1:], i+1)
	case c == 45 || isDig(c):
		return numL(cs, i, eof)
	case c == 116:
		return litL(cs, i, "true")
	case c == 102:
		return litL(cs, i, "false")
	case c == 110:
		return litL(cs, i, "null")
	}
	return 2, i
}

func goL(cs []byte, i int, stk []byte, st int, eOK bool, eof bool) (int, int) {
	for {
		if len(cs) == 0 {
			return 1, i
		}
		c, r := cs[0], cs[1:]
		if spB(c) {
			cs, i = r, i+1
			continue
		}
		if st == 0 {
			if c == 91 || c == 123 {
				if len(stk) >= 10000 {
					return 2, i
				}
				stk = append([]byte{c}, stk...)
				if c == 123 {
					st = 2
				} else {
					st = 0
				}
				cs, i, eOK = r, i+1, true
				continue
			} else if c == 93 && eOK && len(stk) > 0 && stk[0] == 91 {
				if len(stk) == 1 {
					return 0, i + 1
				}
				cs, i, stk, st, eOK = r, i+1, stk[1:], 1, false
				continue
			}
			p1, p2 := scalarL(cs, i, eof && len(stk) == 0)
			if p1 != 0 {
				return p1, p2
			}
			if len(stk) == 0 {
				return 0, p2
			}
			d := p2 - i - 1
			if d > len(r) {
				d = len(r)
			}
			cs, i, st, eOK = r[d:], p2, 1, false
			continue
		} else if st == 1 {
			if len(stk) == 0 {
				return 2, i
			}
			top := stk[0]
			if c == 44 {
				if top == 123 {
					st = 2
				} else {
					st = 0
				}
				cs, i = r, i+1
				continue
			} else if (c == 93 && top == 91) || (c == 125 && top == 123) {
				if len(stk) == 1 {
					return 0, i + 1
				}
				cs, i, stk, st = r, i+1, stk[1:], 1
				continue
			}
			return 2, i
		} else if st == 2 {
			if c == 125 && eOK {
				if len(stk) == 1 { // stk.tail = []
					return 0, i + 1
				}
				cs, i, stk, st, eOK = r, i+1, stk[1:], 1, false
				continue
			} else if c != 34 {
				return 2, i
			}
			p1, p2 := strL(r, i+1)
			if p1 != 0 {
				return p1, p2
			}
			d := p2 - i - 1
			cs, i, st, eOK = r[d:], p2, 3, false
			continue
		} else {
			if c != 58 {
				return 2, i
			}
			cs, i, st = r, i+1, 0
			continue
		}
	}
}

func scanL(b []byte, eof bool) (int, int) { return goL(b, 0, nil, 0, false, eof) }

func leadSpace(bs []byte) int {
	n := 0
	for n < len(bs) && spB(bs[n]) {
		n++
	}
	return n
}
func drop(bs []byte, k int) []byte {
	if k > len(bs) {
		return nil
	}
	return bs[k:]
}
func get(bs []byte, k int) (byte, bool) {
	if k < len(bs) && k >= 0 {
		return bs[k], true
	}
	return 0, false
}
func skipFrom(bs []byte, k int) int { return k + leadSpace(drop(bs, k)) }
func skipEnd(bs []byte, k int) int  { return skipFrom(bs, k) }

func arrLoop(bs []byte, f, k int) ([][]byte, bool) {
	if f == 0 {
		return nil, false
	}
	s, n := scanL(drop(bs, k), true)
	if s != 0 {
		return nil, false
	}
	el := drop(bs, k)
	if n < len(el) {
		el = el[:n]
	}
	c, ok := get(bs, skipFrom(bs, k+n))
	if ok && c == 93 {
		return [][]byte{el}, true
	} else if ok && c == 44 {
		rest, ok2 := arrLoop(bs, f-1, skipFrom(bs, k+n)+1)
		if !ok2 {
			return nil, false
		}
		return append([][]byte{el}, rest...), true
	}
	return nil, false
}
func arrElems(bs []byte) ([][]byte, bool) {
	c, ok := get(bs, leadSpace(bs))
	if !(ok && c == 91) {
		return nil, false
	}
	c2, ok2 := get(bs, skipFrom(bs, leadSpace(bs)+1))
	if ok2 && c2 == 93 {
		return [][]byte{}, true
	}
	return arrLoop(bs, len(bs), skipFrom(bs, leadSpace(bs)+1))
}

// ---- jsoncodec helpers ----
func getD(bs []byte, j int) byte {
	if j < len(bs) && j >= 0 {
		return bs[j]
	}
	return 0
}
func hex4Ok(bs []byte, k int) bool {
	return k+4 <= len(bs) && isHexB(getD(bs, k)) && isHexB(getD(bs, k+1)) && isHexB(getD(bs, k+2)) && isHexB(getD(bs, k+3))
}
func hexW(c byte) uint64 {
	if isDig(c) {
		return uint64(c - 48)
	} else if c >= 97 && c <= 102 {
		return uint64(c-97) + 10
	} else if c >= 65 && c <= 70 {
		return uint64(c-65) + 10
	}
	return 0
}
func hex4V(bs []byte, k int) uint64 {
	if k+4 <= len(bs) {
		return hexW(getD(bs, k))*4096 + hexW(getD(bs, k+1))*256 + hexW(getD(bs, k+2))*16 + hexW(getD(bs, k+3))
	}
	return 0
}
func surPair(bs []byte, j int) bool {
	return hex4V(bs, j+2) <= 56319 && j+7 < len(bs) && getD(bs, j+6) == 92 && getD(bs, j+7) == 117 &&
		hex4Ok(bs, j+8) && 56320 <= hex4V(bs, j+8) && hex4V(bs, j+8) <= 57343
}
func escUEnd(bs []byte, j int) int {
	if !hex4Ok(bs, j+2) {
		return j + 1
	}
	v := hex4V(bs, j+2)
	if v < 55296 || 57343 < v {
		return j + 6
	}
	if surPair(bs, j) {
		return j + 12
	}
	return j + 6
}
func escFEnd(bs []byte, j int) int {
	if len(bs) <= j+1 {
		return j + 1
	}
	e := getD(bs, j+1)
	if strings.IndexByte("\"\\/bfnrt", e) >= 0 {
		return j + 2
	}
	if e == 117 {
		return escUEnd(bs, j)
	}
	return j + 1
}
func loB(c byte) byte {
	switch c {
	case 0xe0:
		return 0xa0
	case 0xf0:
		return 0x90
	}
	return 0x80
}
func hiB(c byte) byte {
	switch c {
	case 0xed:
		return 0x9f
	case 0xf4:
		return 0x8f
	}
	return 0xbf
}
func seqLenB(c, c1, c2, c3 byte) int {
	if c < 194 || 244 < c {
		return 1
	}
	if c1 < loB(c) || hiB(c) < c1 {
		return 1
	}
	if c < 224 {
		return 2
	}
	if c2 < 128 || 191 < c2 {
		return 1
	}
	if c < 240 {
		return 3
	}
	if c3 < 128 || 191 < c3 {
		return 1
	}
	return 4
}
func stepEnd(bs []byte, j int) int {
	c := getD(bs, j)
	if c == 92 {
		return escFEnd(bs, j)
	}
	if c < 0x80 {
		return j + 1
	}
	n := seqLenB(c, getD(bs, j+1), getD(bs, j+2), getD(bs, j+3))
	return j + n
}
func unqEnd(bs []byte, j int) int {
	for j < len(bs) && getD(bs, j) != 34 {
		j = stepEnd(bs, j)
	}
	return j
}

func jAt(bs []byte, i int) (int, byte, bool) {
	if i > len(bs) {
		return 0, 0, false
	}
	j := skipEnd(bs, i)
	c, ok := get(bs, j)
	return j, c, ok
}
func jEnd(bs []byte, j int) (int, bool) {
	if j > len(bs) {
		return 0, false
	}
	s, n := scanL(drop(bs, j), true)
	if s != 0 {
		return 0, false
	}
	return j + n, true
}
func jEmpty(bs []byte, j int) (bool, int, bool) {
	if j >= len(bs) {
		return false, 0, false
	}
	c, ok := get(bs, skipEnd(bs, j+1))
	if !ok {
		return false, 0, false
	}
	if c == 93 || c == 125 {
		return true, skipEnd(bs, j+1) + 1, true
	}
	return false, j + 1, true
}
func jNext(bs []byte, k int) (bool, int, bool) {
	j, c, ok := jAt(bs, k)
	if !ok {
		return false, 0, false
	}
	return c == 44, j + 1, true
}
func jMem(bs []byte, k int) (string, int, bool) {
	if k > len(bs) {
		return "", 0, false
	}
	s := skipEnd(bs, k)
	c, ok := get(bs, s)
	if !ok || c != 34 {
		return "", 0, false
	}
	e := unqEnd(bs, s+1)
	if e >= len(bs) {
		return "", 0, false
	}
	// key contents: only exact keys matter here (plain ASCII keys)
	return string(bs[s+1 : e]), skipEnd(bs, e+1) + 1, true
}

// jStr: status (0 Set,1 Keep,2 TypeErr), index after
func jStr(bs []byte, i int) (int, int, bool) {
	j, c, ok := jAt(bs, i)
	if !ok {
		return 0, 0, false
	}
	if c == 34 {
		return 0, unqEnd(bs, j+1) + 1, true
	}
	k, ok := jEnd(bs, j)
	if !ok {
		return 0, 0, false
	}
	if c == 110 {
		return 1, k, true
	}
	return 2, k, true
}
func jScalar(bs []byte, i int) (int, bool) { // jBool / jUint: stuck iff jAt or jEnd none
	j, _, ok := jAt(bs, i)
	if !ok {
		return 0, false
	}
	return jEnd(bs, j)
}

func strsLoop(bs []byte, f, k int) (int, bool) {
	for {
		if f == 0 {
			return 0, false
		}
		_, k1, ok := jStr(bs, k)
		if !ok {
			return 0, false
		}
		more, k2, ok := jNext(bs, k1)
		if !ok {
			return 0, false
		}
		if !more {
			return k2, true
		}
		f, k = f-1, k2
	}
}

// decStrs: nilAfter (0 keep,1 null(nil),2 arr(non-nil)), index, ok
func decStrs(bs []byte, i int, isNil bool) (int, int, bool) {
	j, c, ok := jAt(bs, i)
	if !ok {
		return 0, 0, false
	}
	if c == 110 {
		return 1, j + 4, true
	}
	if c != 91 {
		k, ok := jEnd(bs, j)
		return 0, k, ok
	}
	emp, k, ok := jEmpty(bs, j)
	if !ok {
		return 0, 0, false
	}
	if emp {
		return 2, k, true
	}
	if !isNil {
		return 0, 0, false
	}
	k2, ok := strsLoop(bs, len(bs)+1, k)
	return 2, k2, ok
}

func fieldOf(key string) string {
	for _, f := range []string{"id", "peerURLs", "isLearner", "name", "clientURLs"} {
		if key == f {
			return f
		}
	}
	for _, f := range []string{"id", "peerURLs", "isLearner", "name", "clientURLs"} {
		if strings.EqualFold(key, f) {
			return f
		}
	}
	return ""
}

type st struct{ peerNil, clientNil bool }

func memMember(bs []byte, i int, key string, s *st) (int, bool) {
	switch fieldOf(key) {
	case "id", "isLearner":
		return jScalar(bs, i)
	case "name":
		_, k, ok := jStr(bs, i)
		return k, ok
	case "peerURLs":
		r, k, ok := decStrs(bs, i, s.peerNil)
		if ok && r != 0 {
			s.peerNil = r == 1
		}
		return k, ok
	case "clientURLs":
		r, k, ok := decStrs(bs, i, s.clientNil)
		if ok && r != 0 {
			s.clientNil = r == 1
		}
		return k, ok
	}
	if i > len(bs) {
		return 0, false
	}
	return jEnd(bs, skipEnd(bs, i))
}

func memLoop(bs []byte, f, k int, s *st) bool {
	for {
		if f == 0 {
			return false
		}
		key, k1, ok := jMem(bs, k)
		if !ok {
			return false
		}
		k2, ok := memMember(bs, k1, key, s)
		if !ok {
			return false
		}
		more, k3, ok := jNext(bs, k2)
		if !ok {
			return false
		}
		if !more {
			return true
		}
		f, k = f-1, k3
	}
}

func memRunT(bs []byte) bool {
	s := &st{true, true}
	j, c, ok := jAt(bs, 0)
	if !ok {
		return false
	}
	if c == 110 {
		return true
	}
	if c != 123 {
		_, ok := jEnd(bs, j)
		return ok
	}
	emp, k, ok := jEmpty(bs, j)
	if !ok {
		return false
	}
	if emp {
		return true
	}
	return memLoop(bs, len(bs)+1, k, s)
}

func memValid(bs []byte) bool {
	s, n := scanL(bs, true)
	return s == 0 && skipEnd(bs, n) == len(bs)
}
func isNull(e []byte) bool { // conservative: exact "null" after whitespace
	t := bytes.TrimLeft(e, " \t\r\n")
	return bytes.HasPrefix(t, []byte("null"))
}

// ---- the real types ----
type ID uint64
type RaftAttributes struct {
	PeerURLs  []string `json:"peerURLs"`
	IsLearner bool     `json:"isLearner,omitempty"`
}
type Attributes struct {
	Name       string   `json:"name,omitempty"`
	ClientURLs []string `json:"clientURLs,omitempty"`
}
type Member struct {
	ID ID `json:"id"`
	RaftAttributes
	Attributes
}

var special = []string{"\"", "\\", "<", ">", "&", " ", " ", "\x00", "\x1f", "\x7f", "\n", "\t", "\b", "\f", "\r",
	"\xff", "\xc3", "\xed\xa0\x80", "\xf4\x90\x80\x80", "é", "😀", "�", "\\u", "/", "[", "]", "{", "}", ",", ":", "null", " "}

func rstr(r *rand.Rand) string {
	n := r.Intn(12)
	var b strings.Builder
	for i := 0; i < n; i++ {
		switch r.Intn(3) {
		case 0:
			b.WriteString(special[r.Intn(len(special))])
		case 1:
			b.WriteByte(byte(r.Intn(256)))
		default:
			b.WriteRune(rune(r.Intn(0x110000)))
		}
	}
	return b.String()
}
func rstrs(r *rand.Rand) []string {
	switch r.Intn(4) {
	case 0:
		return nil
	case 1:
		return []string{}
	}
	n := r.Intn(5)
	xs := make([]string, n)
	for i := range xs {
		xs[i] = rstr(r)
	}
	return xs
}

func check(t *testing.T, w []byte) {
	es, ok := arrElems(w)
	if !ok {
		return
	}
	for _, e := range es {
		if isNull(e) {
			continue
		}
		if memValid(e) && !memRunT(e) {
			t.Fatalf("STUCK on element %q of %q", e, w)
		}
	}
}

func TestEncoderOutput(t *testing.T) {
	r := rand.New(rand.NewSource(1))
	elemsSeen := 0
	for it := 0; it < 200000; it++ {
		var ms []*Member
		if r.Intn(20) != 0 {
			n := r.Intn(5)
			ms = make([]*Member, n)
			for i := range ms {
				id := r.Uint64()
				if r.Intn(5) == 0 {
					id = []uint64{0, ^uint64(0), 1}[r.Intn(3)]
				}
				ms[i] = &Member{ID: ID(id), RaftAttributes: RaftAttributes{rstrs(r), r.Intn(2) == 0}, Attributes: Attributes{rstr(r), rstrs(r)}}
			}
		}
		var buf bytes.Buffer
		if err := json.NewEncoder(&buf).Encode(ms); err != nil {
			t.Fatal(err)
		}
		w := buf.Bytes()
		if !utf8.Valid(w) {
			t.Fatalf("invalid utf8 output %q", w)
		}
		if es, ok := arrElems(w); ok {
			elemsSeen += len(es)
			for _, e := range es {
				if !memValid(e) {
					t.Fatalf("element not memValid (vacuous) %q", e)
				}
			}
		} else if len(ms) > 0 {
			t.Fatalf("arrElems none on %q", w)
		}
		check(t, w)
		// every prefix (what a client reads of a cut-short answer)
		if it%50 == 0 {
			for p := 0; p <= len(w); p++ {
				check(t, w[:p])
			}
		}
	}
	t.Logf("elements checked: %d", elemsSeen)
}

// Sanity: the transcription does get stuck where the Lean says (a repeated URL key).
func TestStuckSanity(t *testing.T) {
	e := []byte(`{"id":1,"peerURLs":["a"],"peerURLs":["b"]}`)
	if !memValid(e) || memRunT(e) {
		t.Fatal("expected stuck on repeated key")
	}
	if !memRunT([]byte(`{"id":1,"peerURLs":["a"],"name":"x\"\\< é","clientURLs":["b","c"],"isLearner":true}`)) {
		t.Fatal("unexpected stuck")
	}
}

// Other bodies Go's server / mux / etcd write at GET /members: none is an array.
func TestOtherBodies(t *testing.T) {
	for _, b := range []string{"404 page not found\n", "Method Not Allowed\n", "bad path\n",
		"<a href=\"/members\">Moved Permanently</a>.\n\n", "", "null\n",
		"400 Bad Request", "431 Request Header Fields Too Large", "Unsupported transfer encoding",
		"505 HTTP Version Not Supported: unsupported protocol version"} {
		if _, ok := arrElems([]byte(b)); ok {
			t.Fatalf("arrElems some on %q", b)
		}
	}
}

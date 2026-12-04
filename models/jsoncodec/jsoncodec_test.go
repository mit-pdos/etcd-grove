package jsoncodec

import (
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"math/rand"
	"reflect"
	"strings"
	"testing"
	"unicode"
	"unicode/utf16"
	"unicode/utf8"

	"models.lab/internal/stuck"
)

const alpha = "{}[],:\" \n\t0123-.eE+tfrulnasx\\/bAF\xff\x7f\x01"

func rndText(r *rand.Rand, n int) []byte {
	b := make([]byte, r.Intn(n))
	for i := range b {
		b[i] = alpha[r.Intn(len(alpha))]
	}
	return b
}

// TestValid: Valid is real encoding/json's Valid on random texts over JSON's syntax.
func TestValid(t *testing.T) {
	r := rand.New(rand.NewSource(1))
	for it := 0; it < 500000; it++ {
		b := rndText(r, 14)
		if got, want := Valid(b), json.Valid(b); got != want {
			t.Fatalf("Valid(%q) = %v, real %v", b, got, want)
		}
	}
	for _, d := range []int{9999, 10000, 10001, 20000} {
		for _, s := range []string{strings.Repeat("[", d) + strings.Repeat("]", d),
			strings.Repeat(`{"a":`, d) + "1" + strings.Repeat("}", d)} {
			if got, want := Valid([]byte(s)), json.Valid([]byte(s)); got != want {
				t.Fatalf("Valid(depth %d) = %v, real %v", d, got, want)
			}
		}
	}
	for _, s := range []string{`"\u00e9\n\/"`, `"\uD800"`, `"\u12"`, `"\x"`, "\"\xc3\xa9\"", `[1`, `[`, `[[[[1]]]]`, `{"a":{"b":[true,false,null]}}`, `-0.5e+10`, `"x y"`, ` 0 `, `01`, `[1,]`, `{"a"}`, `1.`, `-`, `1e`, `[`} {
		if got, want := Valid([]byte(s)), json.Valid([]byte(s)); got != want {
			t.Fatalf("Valid(%q) = %v, real %v", s, got, want)
		}
	}
}

// TestScanStream: on a stream (then EOF), Scan(b, true) says Done exactly when real Decoder's
// first Decode succeeds, with the value it decodes; More when it reports io.EOF or
// io.ErrUnexpectedEOF; Bad on a syntax error. And Scan(b, false) on every prefix of a value is
// More, unless the prefix is a complete number or literal followed by nothing (Done needs eof
// or a following byte for a number).
func TestScanStream(t *testing.T) {
	r := rand.New(rand.NewSource(2))
	for it := 0; it < 300000; it++ {
		b := rndText(r, 16)
		var raw json.RawMessage
		err := json.NewDecoder(bytes.NewReader(b)).Decode(&raw)
		st, end := Scan(b, true)
		switch {
		case err == nil:
			if st != Done || string(bytes.TrimSpace(b[:end])) != string(raw) {
				t.Fatalf("%q: real %q, Scan %d %d", b, raw, st, end)
			}
		case err == io.EOF || err == io.ErrUnexpectedEOF:
			if st != More {
				t.Fatalf("%q: real %v, Scan %d %d", b, err, st, end)
			}
		default:
			if st != Bad {
				t.Fatalf("%q: real %v, Scan %d %d", b, err, st, end)
			}
		}
		if st == Done {
			// a prefix of a complete value without eof: More, or Done at the same value
			for cut := 0; cut < int(end); cut++ {
				s2, e2 := Scan(b[:cut], false)
				if s2 == Bad || (s2 == Done && e2 > uint64(cut)) {
					t.Fatalf("Scan(%q, false) = %d %d (the whole: %q)", b[:cut], s2, e2, b)
				}
			}
		}
	}
}

// TestEncode: the encoders' bytes are real encoding/json's.
func TestEncode(t *testing.T) {
	r := rand.New(rand.NewSource(3))
	for it := 0; it < 100000; it++ {
		x := r.Uint64() >> uint(r.Intn(64))
		w, _ := json.Marshal(x)
		if g := AppendUint(nil, x); string(g) != string(w) {
			t.Fatalf("AppendUint(%d) = %s, real %s", x, g, w)
		}
		w, _ = json.Marshal(struct {
			X uint64 `json:",string"`
		}{x})
		if g := "{\"X\":" + string(AppendQuotedUint(nil, x)) + "}"; g != string(w) {
			t.Fatalf("AppendQuotedUint(%d) = %s, real %s", x, g, w)
		}
	}
}

// TestAppendString: AppendString is real encoding/json's Marshal of a string, on every string of up
// to two bytes, every three-byte string starting at 0xe0 or above, random strings mixing ASCII,
// control bytes, '<', '>', '&', valid and invalid UTF-8, U+2028/U+2029; and seqLen is
// utf8.DecodeRuneInString's size at every byte of 0x80 or above (every lead byte against every
// second and third byte, the fourth over the bytes around its range's bounds).
func TestAppendString(t *testing.T) {
	check := func(s string) {
		w, err := json.Marshal(s)
		if err != nil {
			t.Fatalf("real Marshal(%q): %v", s, err)
		}
		if g := AppendString([]byte("x"), s); string(g) != "x"+string(w) {
			t.Fatalf("AppendString(%q) = %s, real %s", s, g[1:], w)
		}
	}
	check("")
	for a := 0; a < 256; a++ {
		check(string([]byte{byte(a)}))
		for b := 0; b < 256; b++ {
			check(string([]byte{byte(a), byte(b)}))
		}
	}
	for a := 0xe0; a < 256; a++ {
		for b := 0; b < 256; b++ {
			for c := 0; c < 256; c++ {
				check(string([]byte{byte(a), byte(b), byte(c)}))
			}
		}
	}
	pieces := []string{"a", "Z", "~", " ", "\"", "\\", "/", "<", ">", "&", "\x00", "\x1f", "\x7f", "\b",
		"\f", "\n", "\r", "\t", "\u00e9", "\u20ac", "\U0001f600", "\u2028", "\u2029", "\ufffd",
		"\xff", "\xc3", "\xe2\x80", "\xf0\x9f\x98", "\xed\xa0\x80", "\xc0\x80", "\xf4\x90\x80\x80"}
	r := rand.New(rand.NewSource(7))
	for it := 0; it < 200000; it++ {
		var sb strings.Builder
		for i := r.Intn(12); i > 0; i-- {
			sb.WriteString(pieces[r.Intn(len(pieces))])
		}
		check(sb.String())
	}
	edge := []byte{0x00, 0x7f, 0x80, 0x81, 0x8f, 0x90, 0x9f, 0xa0, 0xbf, 0xc0, 0xff}
	for a := 0x80; a < 256; a++ {
		for b := 0; b < 256; b++ {
			for c := 0; c < 256; c++ {
				for _, d := range edge {
					for _, s := range []string{string([]byte{byte(a), byte(b), byte(c), d}),
						string([]byte{byte(a), byte(b), byte(c)}), string([]byte{byte(a), byte(b)}),
						string([]byte{byte(a)})} {
						_, want := utf8.DecodeRuneInString(s)
						if got := seqLen(s, 0); got != uint64(want) {
							t.Fatalf("seqLen(%q) = %d, utf8 %d", s, got, want)
						}
					}
				}
			}
		}
	}
}

func TestEncodeInt(t *testing.T) {
	r := rand.New(rand.NewSource(4))
	for it := 0; it < 100000; it++ {
		x := int64(r.Uint64() >> uint(r.Intn(64)))
		if r.Intn(2) == 0 {
			x = -x
		}
		if it < 4 {
			x = []int64{-9223372036854775808, 9223372036854775807, 0, -1}[it]
		}
		w, _ := json.Marshal(x)
		if g := AppendInt(nil, x); string(g) != string(w) {
			t.Fatalf("AppendInt(%d) = %s, real %s", x, g, w)
		}
		w, _ = json.Marshal(struct {
			X int64 `json:",string"`
		}{x})
		if g := "{\"X\":" + string(AppendQuotedInt(nil, x)) + "}"; g != string(w) {
			t.Fatalf("AppendQuotedInt(%d) = %s, real %s", x, g, w)
		}
	}
	for _, v := range []bool{true, false} {
		w, _ := json.Marshal(v)
		if g := AppendBool(nil, v); string(g) != string(w) {
			t.Fatalf("AppendBool(%v) = %s", v, g)
		}
	}
}

type raw []byte

func (m raw) MarshalJSON() ([]byte, error) { return m, nil }

// TestCompact: AppendCompact is what real encoding/json makes of a MarshalJSON method's output.
func TestCompact(t *testing.T) {
	r := rand.New(rand.NewSource(4))
	nStuck := 0
	defer func() { t.Logf("AppendCompact: %d stuck (not modelled)", nStuck) }()
	for it := 0; it < 300000; it++ {
		b := rndText(r, 16)
		w, werr := json.Marshal(raw(b))
		var g []byte
		var ok bool
		o, pv := stuck.Run(func() { g, ok = AppendCompact([]byte("x"), b) })
		if o == stuck.Panicked {
			t.Fatalf("AppendCompact(%q) panicked: %v; real %q %v", b, pv, w, werr)
		}
		if o == stuck.Stuck {
			// outside the subset (not modelled: it blocks): a string with an escape or a non-ASCII byte
			if !bytes.ContainsAny(b, "\\\xff\x7f") || werr != nil {
				t.Fatalf("AppendCompact(%q) blocked; real %q %v", b, w, werr)
			}
			nStuck++
			continue
		}
		if (werr == nil) != ok || (ok && string(g) != "x"+string(w)) {
			t.Fatalf("AppendCompact(%q) = %q %v, real %q %v", b, g, ok, w, werr)
		}
	}
}

// TestScalars: Uint, QuotedUint, String and Bool decode as real encoding/json does into a
// struct field (set, kept, or an error that leaves it).
func TestScalars(t *testing.T) {
	vals := []string{"0", "7", "255", "256", "-0", "-1", "1.0", "1e2", "1E0", "4294967295", "4294967296",
		"18446744073709551615", "18446744073709551616", "99999999999999999999", "null", "true", "false",
		`""`, `"x"`, `"12"`, `"012"`, `"null"`, `" 1"`, `"1 "`, `"-1"`, `"256"`, `"1e2"`, `[]`, `{}`, `[1]`,
		`{"a":1}`, `"18446744073709551616"`, `"true"`, `"+1"`, `"+"`, `"-"`, `"-0"`, `"+0"`, `"-128"`, `"-129"`,
		`"127"`, `"128"`, "-128", "-129", "127", "128", `"-9223372036854775808"`, `"-9223372036854775809"`,
		"-9223372036854775808", "-9223372036854775809", "9223372036854775807", "9223372036854775808",
		`"00"`, `"-00"`, `"+-1"`, `"1_0"`, `"0x10"`, `"nul"`, `"nulll"`, `"Null"`, "-0.0", "-1e0", `"\u0037"`,
		`"\u006eull"`, `"1\n"`}
	for _, v := range vals {
		data := []byte(`{"a": ` + v + ` }`)
		pos := uint64(5)
		{
			p := struct{ A uint8 }{A: 42}
			err := json.Unmarshal(data, &p)
			x, st, k := Uint(data, pos, 255)
			check(t, "uint8", v, err, p.A == 42, uint64(p.A) == x, st, k, data)
		}
		{
			p := struct{ A uint64 }{A: 42}
			err := json.Unmarshal(data, &p)
			x, st, k := Uint(data, pos, 18446744073709551615)
			check(t, "uint64", v, err, p.A == 42, p.A == x, st, k, data)
		}
		{
			p := struct {
				A uint32 `json:",string"`
			}{A: 42}
			err := json.Unmarshal(data, &p)
			var x, st, k uint64
			if escaped(t, "uint32,string", v, err, func() { x, st, k = QuotedUint(data, pos, 4294967295) }) {
				check(t, "uint32,string", v, err, p.A == 42, uint64(p.A) == x, st, k, data)
			}
		}
		{
			p := struct {
				A uint64 `json:",string"`
			}{A: 42}
			err := json.Unmarshal(data, &p)
			var x, st, k uint64
			if escaped(t, "uint64,string", v, err, func() { x, st, k = QuotedUint(data, pos, 18446744073709551615) }) {
				check(t, "uint64,string", v, err, p.A == 42, p.A == x, st, k, data)
			}
		}
		{
			p := struct{ A int8 }{A: 42}
			err := json.Unmarshal(data, &p)
			x, st, k := Int(data, pos, 127)
			check(t, "int8", v, err, p.A == 42, int64(p.A) == x, st, k, data)
		}
		{
			p := struct{ A int64 }{A: 42}
			err := json.Unmarshal(data, &p)
			x, st, k := Int(data, pos, 9223372036854775807)
			check(t, "int64", v, err, p.A == 42, p.A == x, st, k, data)
		}
		{
			p := struct {
				A int8 `json:",string"`
			}{A: 42}
			err := json.Unmarshal(data, &p)
			var x int64
			var st, k uint64
			if escaped(t, "int8,string", v, err, func() { x, st, k = QuotedInt(data, pos, 127) }) {
				check(t, "int8,string", v, err, p.A == 42, int64(p.A) == x, st, k, data)
			}
		}
		{
			p := struct {
				A int64 `json:",string"`
			}{A: 42}
			err := json.Unmarshal(data, &p)
			var x int64
			var st, k uint64
			if escaped(t, "int64,string", v, err, func() { x, st, k = QuotedInt(data, pos, 9223372036854775807) }) {
				check(t, "int64,string", v, err, p.A == 42, p.A == x, st, k, data)
			}
		}
		{
			p := struct{ A string }{A: "q"}
			err := json.Unmarshal(data, &p)
			var x string
			var st, k uint64
			if !escaped(t, "string", v, err, func() { x, st, k = String(data, pos) }) {
				t.Errorf("string from %s: blocked (real: %v)", v, err)
			}
			check(t, "string", v, err, p.A == "q", p.A == x, st, k, data)
		}
		{
			p := struct{ A bool }{A: true}
			err := json.Unmarshal(data, &p)
			x, st, k := Bool(data, pos)
			_ = x
			check(t, "bool", v, err, p.A, p.A == x, st, k, data)
		}
	}
}

// escaped runs f; it reports whether f returned. f may block (not modelled) only for a string
// holding an escape sequence (real encoding/json unescapes it first); a panic fails.
func escaped(t *testing.T, ty, v string, err error, f func()) (returned bool) {
	t.Helper()
	o, x := stuck.Run(f)
	switch {
	case o == stuck.Panicked:
		t.Errorf("%s from %s: panic %v (real: %v)", ty, v, x, err)
	case o == stuck.Stuck && !strings.Contains(v, "\\"):
		t.Errorf("%s from %s: blocked (not modelled) (real: %v)", ty, v, err)
	}
	return o == stuck.Returned
}

func check(t *testing.T, ty, v string, err error, kept, same bool, st, k uint64, data []byte) {
	t.Helper()
	ok := false
	switch {
	case err != nil:
		ok = st == TypeErr && kept
	case kept:
		ok = st == Keep || (st == Set && same)
	default:
		ok = st == Set && same
	}
	if !ok {
		t.Errorf("%s from %s: status %d, real: err %v, field kept %v, same %v", ty, v, st, err, kept, same)
	}
	if SkipSpace(data, k) != uint64(len(data)-1) {
		t.Errorf("%s from %s: end %d", ty, v, k)
	}
}

// TestFold: FoldEq is encoding/json's case-insensitive key match (ASCII names; TestKeyMatch has
// the rest).
func TestFold(t *testing.T) {
	type S struct {
		A uint64 `json:"view_num"`
	}
	for _, k := range []string{"view_num", "VIEW_NUM", "View_Num", "viewnum", "view_nu", "view_numx", "vIeW_nUm"} {
		var s S
		json.Unmarshal([]byte(`{"`+k+`":5}`), &s)
		if (s.A == 5) != FoldEq(k, "view_num") {
			t.Errorf("FoldEq(%q): %v, real %v", k, FoldEq(k, "view_num"), s.A == 5)
		}
	}
}

type rawHolder struct{ R json.RawMessage }

// TestNesting: Nesting is the depth real encoding/json's encoder counts for a raw value: a raw
// value of nesting n inside d containers (its holder one of them) is written iff d+n <= MaxDepth
// (random valid texts, each at the limit and one past it).
func TestNesting(t *testing.T) {
	r := rand.New(rand.NewSource(5))
	n := 0
	for it := 0; n < 200 && it < 2000000; it++ {
		b := rndText(r, 16)
		if !Valid(b) {
			continue
		}
		n++
		k := Nesting(b)
		for _, d := range []uint64{MaxDepth - k, MaxDepth - k + 1} {
			var v any = rawHolder{json.RawMessage(b)}
			for i := uint64(1); i < d; i++ {
				v = []any{v}
			}
			_, err := json.Marshal(v)
			if (err == nil) != (d+k <= MaxDepth) {
				t.Fatalf("Nesting(%q) = %d: inside %d containers real Marshal err %v", b, k, d, err)
			}
		}
	}
	if n < 200 {
		t.Fatalf("only %d valid texts", n)
	}
}

// strPieces: the pieces TestStrDecode builds a string's contents from: plain ASCII, every escape
// of JSON (\" \\ \/ \b \f \n \r \t, \u in either case), \u escapes of control and non-ASCII
// characters, of surrogates (paired, unpaired, reversed, a high one before a non-surrogate
// escape), raw valid UTF-8 (2, 3 and 4 bytes, U+2028, U+FFFD) and invalid UTF-8 (a stray
// continuation byte, a truncated sequence, an overlong form, an encoded surrogate, above U+10FFFF).
var strPieces = esc([]string{"a", "Z", "~", " ", "<", "&", "\x7f", `\"`, `\\`, `\/`, `\b`, `\f`, `\n`,
	`\r`, `\t`, "%u0041", "%u00e9", "%u00E9", "%u0000", "%u001f", "%u007f", "%u0080", "%u07ff",
	"%u0800", "%u20ac", "%u2028", "%ufffd", "%uFFFF", "%ud83d%ude00", "%uD83D%uDE00", "%udbff%udfff",
	"%ud800%udc00", "%ud83d", "%ude00", "%udc00%ud800", "%ud83d%u0041", "%ud83d%ud83d", "%ud83dx",
	"%u005c", "%u0022", "\xc3\xa9", "\xe2\x82\xac", "\U0001f600", "\xe2\x80\xa8", "\xef\xbf\xbd", "\U0010ffff", "\xff",
	"\x80", "\xc3", "\xe2\x80", "\xf0\x9f\x98", "\xed\xa0\x80", "\xc0\xaf", "\xf4\x90\x80\x80", "\xf8"})

// esc writes each "%u" of ps as a JSON \u escape's backslash and u.
func esc(ps []string) []string {
	for i := range ps {
		ps[i] = strings.ReplaceAll(ps[i], "%u", "\\u")
	}
	return ps
}

// strDecode decodes the JSON string s with the model's Str (and String, inside an object) and with
// real encoding/json, failing on a difference (or if the model blocks or panics).
func strDecode(t *testing.T, s string) {
	t.Helper()
	b := []byte(s)
	var want string
	if err := json.Unmarshal(b, &want); err != nil {
		t.Fatalf("real Unmarshal(%q): %v", s, err)
	}
	var got string
	var end uint64
	if o, p := stuck.Run(func() { got, end = Str(b, 0) }); o != stuck.Returned {
		t.Fatalf("Str(%q): %v %v (real %q)", s, o, p, want)
	}
	if got != want || end != uint64(len(b)) {
		t.Fatalf("Str(%q) = %q %d, real %q", s, got, end, want)
	}
	data := []byte(`{"a": ` + s + ` }`)
	var x string
	var st, k uint64
	if o, p := stuck.Run(func() { x, st, k = String(data, 5) }); o != stuck.Returned {
		t.Fatalf("String(%q): %v %v", s, o, p)
	}
	if x != want || st != Set || k != uint64(len(data)-2) {
		t.Fatalf("String(%q) = %q %d %d, real %q", s, x, st, k, want)
	}
}

// TestStrDecode: Str (and String) decode every JSON string as real encoding/json does: each piece
// of strPieces alone and every pair of them, every string of one byte from 0x20 up, every
// \uXXXX and every surrogate pair of a high surrogate with the low ones around the bounds, and
// random strings of the pieces.
func TestStrDecode(t *testing.T) {
	strDecode(t, `""`)
	for _, p := range strPieces {
		strDecode(t, `"`+p+`"`)
		for _, q := range strPieces {
			strDecode(t, `"`+p+q+`"`)
		}
	}
	for c := 0x20; c < 256; c++ {
		if c != '"' && c != '\\' {
			strDecode(t, `"`+string([]byte{byte(c)})+`"`)
		}
	}
	for v := 0; v < 0x10000; v++ {
		strDecode(t, fmt.Sprintf(`"\u%04x"`, v))
	}
	for _, lo := range []int{0x0000, 0x0041, 0xd7ff, 0xd800, 0xdbff, 0xdc00, 0xdc01, 0xdfff, 0xe000, 0xffff} {
		for hi := 0xd700; hi < 0xe100; hi++ {
			strDecode(t, fmt.Sprintf(`"\u%04x\u%04X"`, hi, lo))
		}
	}
	r := rand.New(rand.NewSource(8))
	for it := 0; it < 200000; it++ {
		var sb strings.Builder
		sb.WriteByte('"')
		for i := r.Intn(10); i > 0; i-- {
			sb.WriteString(strPieces[r.Intn(len(strPieces))])
		}
		sb.WriteByte('"')
		strDecode(t, sb.String())
	}
}

// keyT: fields whose names exercise encoding/json's key matching: names equal but for case, ASCII
// and non-ASCII names, delimiters, and Unicode fold sets of more than two runes (K k U+212A, S s
// U+017F, Σ σ ς, Ǆ ǅ ǆ).
type keyT struct {
	F0  int `json:"name"`
	F1  int `json:"NAME"`
	F2  int `json:"Name"`
	F3  int `json:"k"`
	F4  int `json:"ſx"`
	F5  int `json:"a_b"`
	F6  int `json:"a-b"`
	F7  int `json:"üx"`
	F8  int `json:"σς"`
	F9  int `json:"ǅ"`
	F10 int `json:"é/é"`
	F11 int `json:"x\U0001f600"`
	F12 int `json:"ab"`
}

var keyNames = []string{"name", "NAME", "Name", "k", "ſx", "a_b", "a-b", "üx", "σς", "ǅ", "é/é", "x\U0001f600", "ab"}

// keyField: the field of keyT that real encoding/json sets for member key k (written as the JSON
// string k), or -1; and the field the generated decoders' match picks with the model's Member,
// == and FoldEq (exact first, then the first field, in order, whose name FoldEq the key).
func keyField(t *testing.T, k string) (real int, model int) {
	t.Helper()
	data := []byte(`{` + k + `:1}`)
	var v keyT
	if err := json.Unmarshal(data, &v); err != nil {
		t.Fatalf("real Unmarshal(%s): %v", data, err)
	}
	rv := reflect.ValueOf(v)
	real = -1
	for f := 0; f < rv.NumField(); f++ {
		if rv.Field(f).Int() == 1 {
			real = f
		}
	}
	var key string
	var e uint64
	if o, p := stuck.Run(func() { key, e = Member(data, 1) }); o != stuck.Returned {
		t.Fatalf("Member(%s): %v %v", data, o, p)
	}
	if e != uint64(len(data)-2) {
		t.Fatalf("Member(%s): end %d", data, e)
	}
	model = -1
	for f, n := range keyNames {
		if key == n {
			return real, f
		}
	}
	for f, n := range keyNames {
		if FoldEq(key, n) {
			return real, f
		}
	}
	return real, model
}

// TestKeyMatch: a member's key (Member) matches keyT's fields (exact, then FoldEq) as real
// encoding/json matches them: the names themselves, each with its runes in every case of their
// fold set and written raw or as \u escapes (surrogate pairs above U+FFFF) at random, and random
// keys of strPieces.
func TestKeyMatch(t *testing.T) {
	var zero keyT
	if w, _ := json.Marshal(zero); !strings.Contains(string(w), "\"x\U0001f600\"") {
		t.Fatalf("keyT's tags: %s", w)
	}
	orbit := func(c rune) []rune {
		o := []rune{c}
		for x := unicode.SimpleFold(c); x != c; x = unicode.SimpleFold(x) {
			o = append(o, x)
		}
		return o
	}
	r := rand.New(rand.NewSource(9))
	n, matched := 0, 0
	try := func(k string) {
		real, model := keyField(t, k)
		if real != model {
			t.Fatalf("key %s: model field %d, real %d", k, model, real)
		}
		n++
		if real >= 0 {
			matched++
		}
	}
	for _, name := range keyNames {
		try(`"` + name + `"`)
		for it := 0; it < 3000; it++ {
			var sb strings.Builder
			sb.WriteByte('"')
			for _, c := range name {
				o := orbit(c)
				x := o[r.Intn(len(o))]
				switch r.Intn(3) {
				case 0:
					if x >= 0x10000 {
						h, l := utf16.EncodeRune(x)
						fmt.Fprintf(&sb, `\u%04x\u%04X`, h, l)
					} else {
						fmt.Fprintf(&sb, `\u%04x`, x)
					}
				default:
					sb.WriteRune(x)
				}
			}
			if r.Intn(20) == 0 {
				sb.WriteString(strPieces[r.Intn(len(strPieces))])
			}
			sb.WriteByte('"')
			try(sb.String())
		}
	}
	for it := 0; it < 50000; it++ {
		var sb strings.Builder
		sb.WriteByte('"')
		for i := r.Intn(4); i > 0; i-- {
			sb.WriteString(strPieces[r.Intn(len(strPieces))])
		}
		sb.WriteByte('"')
		try(sb.String())
	}
	t.Logf("keys %d, matching a field %d", n, matched)
}

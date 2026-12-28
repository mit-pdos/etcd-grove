// Package pbtext holds the text format that generated String models use (models/protobuf/pbgen_text.py, by
// `pbgen.py --pbtext`: per message type, a method writing the message's text in place of
// protobuf-go's reflection): the encoder of google.golang.org/protobuf v1.36.12's
// internal/encoding/text as prototext.MarshalOptions{Multiline: false}.Format configures it (one
// line, delimiters {}, not ASCII-only), prototext's marshalUnknown, and what github.com/golang/protobuf
// v1.5.4's CompactTextString writes for a scalar.
//
// The trusted claim: each function is the real one it names, a panic included: where the real one
// panics, so does it (a value panic with the same value; a runtime error for a runtime error, whose
// message may name another negative index). protobuf-go adds a second space between two fields or
// not by internal/detrand, a hash of the program's binary, so the same everywhere in a program;
// here each such place is a choice (Choose), so every output of the real one is one of the model's.
// Evidence: pbtext_test.go, and the generated methods' tests (models/pbtexttest).
package pbtext

import (
	"strconv"
	"unicode/utf8"

	"models.lab/pbcodec"
)

// What an Encoder wrote last (internal/encoding/text/encode.go:18-26, encType).
const (
	name         uint64 = 1
	scalar       uint64 = 2
	messageOpen  uint64 = 3
	messageClose uint64 = 4
)

// Encoder is text.Encoder (encode.go:30-42): lastType, out.
type Encoder struct {
	last uint64
	out  []byte
}

// NewEncoder is text.NewEncoder(nil, "", {'{', '}'}, false) (encode.go:56-77).
func NewEncoder() *Encoder {
	return &Encoder{}
}

// String is string(e.Bytes()) (encode.go:80-82; Format, prototext/encode.go:99-100).
func (e *Encoder) String() string {
	return string(e.out)
}

// prepareNext is text.Encoder.prepareNext with no indent (encode.go:218-235): after a scalar or a
// message, a name is preceded by one space, or by two (detrand.Bool).
func (e *Encoder) prepareNext(next uint64) {
	if (e.last == scalar || e.last == messageClose) && next == name {
		e.out = append(e.out, ' ')
		if Choose() {
			e.out = append(e.out, ' ')
		}
	}
	e.last = next
}

// StartMessage is text.Encoder.StartMessage (encode.go:85-88).
func (e *Encoder) StartMessage() {
	e.prepareNext(messageOpen)
	e.out = append(e.out, '{')
}

// EndMessage is text.Encoder.EndMessage (encode.go:91-94).
func (e *Encoder) EndMessage() {
	e.prepareNext(messageClose)
	e.out = append(e.out, '}')
}

// WriteName is text.Encoder.WriteName (encode.go:97-101).
func (e *Encoder) WriteName(s string) {
	e.prepareNext(name)
	e.out = append(e.out, s...)
	e.out = append(e.out, ':')
}

// WriteLiteral is text.Encoder.WriteLiteral (encode.go:211-214).
func (e *Encoder) WriteLiteral(s string) {
	e.prepareNext(scalar)
	e.out = append(e.out, s...)
}

// WriteBool is text.Encoder.WriteBool (encode.go:104-110).
func (e *Encoder) WriteBool(b bool) {
	if b {
		e.WriteLiteral("true")
	} else {
		e.WriteLiteral("false")
	}
}

// WriteInt is text.Encoder.WriteInt (encode.go:198-201).
func (e *Encoder) WriteInt(n int64) {
	e.prepareNext(scalar)
	e.out = strconv.AppendInt(e.out, n, 10)
}

// WriteUint is text.Encoder.WriteUint (encode.go:204-207).
func (e *Encoder) WriteUint(n uint64) {
	e.prepareNext(scalar)
	e.out = strconv.AppendUint(e.out, n, 10)
}

// WriteString is text.Encoder.WriteString (encode.go:113-116).
func (e *Encoder) WriteString(s string) {
	e.prepareNext(scalar)
	e.out = appendString(e.out, s)
}

// hexDigit is the lower-case hexadecimal digit of d (d < 16).
func hexDigit(d byte) byte {
	if d < 10 {
		return '0' + d
	}
	return 'a' + (d - 10)
}

// appendString is appendString(out, s, false) (encode.go:118-165), rune by rune: a quote or a
// backslash after a backslash; \n, \r, \t; any other control character below U+0080, and a byte
// that is not UTF-8, as \x and two digits; U+0080 to U+009F as \u and four; the rest as it is.
func appendString(out []byte, s string) []byte {
	b := append(out, '"')
	i := 0
	for i < len(s) {
		r, n := utf8.DecodeRuneInString(s[i:])
		c := s[i]
		if r == '"' || r == '\\' {
			b = append(b, '\\', c)
		} else if r == '\n' {
			b = append(b, '\\', 'n')
		} else if r == '\r' {
			b = append(b, '\\', 'r')
		} else if r == '\t' {
			b = append(b, '\\', 't')
		} else if r < ' ' || r == 0x7f || (r == utf8.RuneError && n == 1) {
			b = append(b, '\\', 'x', hexDigit(c>>4), hexDigit(c&15))
		} else if r >= 0x80 && r <= 0x9f {
			b = append(b, '\\', 'u', '0', '0', hexDigit(byte(r)>>4), hexDigit(byte(r)&15))
		} else {
			b = append(b, s[i:i+n]...)
		}
		i = i + n
	}
	return append(b, '"')
}

// sliceFrom is b[n:]. The callers' n is negative where protowire's Consume functions fail (they
// return a negative length): a runtime error, slice bounds out of range.
func sliceFrom(b []byte, n int) []byte {
	return b[n:]
}

// length is protowire's length result: n, or a negative number if not ok (its error codes -1 to -6
// are not told apart: only a runtime error's message would show which).
func length(n uint64, ok bool) int {
	if !ok {
		return -1
	}
	return int(n)
}

// groupBody is the contents protowire.ConsumeGroup returns (encoding/protowire/wire.go:499-515)
// for a group of field num whose value, its end tag included, is b: the end tag, which may be a
// denormalized varint, cut off.
func groupBody(num uint64, b []byte) []byte {
	n := uint64(len(b))
	for n > 0 && b[n-1]&0x7f == 0 {
		n = n - 1
	}
	return b[:n-pbcodec.SizeVarint(num<<3)]
}

// WriteUnknown is prototext's marshalUnknown (encoding/prototext/encode.go:305-342): each
// field's number as its name, then its value by wire type (a varint in decimal, a fixed32 or
// fixed64 in hexadecimal, bytes as a string, a group as a message of unknown fields). It panics as
// the real one: slice bounds out of range on a malformed tag or value, and with the real value on
// an end-group tag or a reserved wire type.
func (e *Encoder) WriteUnknown(unknown []byte) {
	b := unknown
	for len(b) > 0 {
		num, typ, tn, tok := pbcodec.ConsumeTag(b)
		b = sliceFrom(b, length(tn, tok))
		e.WriteName(strconv.FormatInt(int64(num), 10))
		n := 0
		if typ == pbcodec.VarintType {
			v, k, ok := pbcodec.ConsumeVarint(b)
			e.WriteUint(v)
			n = length(k, ok)
		} else if typ == pbcodec.Fixed32Type {
			v, k, ok := pbcodec.ConsumeFixed32(b)
			e.WriteLiteral("0x" + strconv.FormatUint(uint64(v), 16))
			n = length(k, ok)
		} else if typ == pbcodec.Fixed64Type {
			v, k, ok := pbcodec.ConsumeFixed64(b)
			e.WriteLiteral("0x" + strconv.FormatUint(v, 16))
			n = length(k, ok)
		} else if typ == pbcodec.BytesType {
			v, k, ok := pbcodec.ConsumeBytes(b)
			e.WriteString(string(v))
			n = length(k, ok)
		} else if typ == pbcodec.StartGroupType {
			e.StartMessage()
			k, ok := pbcodec.SkipField(num, typ, b)
			if ok {
				e.WriteUnknown(groupBody(num, b[:k]))
			}
			e.EndMessage()
			n = length(k, ok)
		} else {
			panic("prototext: error parsing unknown field wire type: " + strconv.FormatUint(typ, 10))
		}
		b = sliceFrom(b, n)
	}
}

// AppendCompactString is what github.com/golang/protobuf v1.5.4's textWriter.writeQuotedString
// (proto/text_encode.go:407-430) appends: a byte outside 0x20..0x7e as a backslash and three octal digits.
func AppendCompactString(out []byte, s string) []byte {
	b := append(out, '"')
	i := 0
	for i < len(s) {
		c := s[i]
		if c == '\n' {
			b = append(b, '\\', 'n')
		} else if c == '\r' {
			b = append(b, '\\', 'r')
		} else if c == '\t' {
			b = append(b, '\\', 't')
		} else if c == '"' || c == '\\' {
			b = append(b, '\\', c)
		} else if c >= 0x20 && c < 0x7f {
			b = append(b, c)
		} else {
			b = append(b, '\\', '0'+c>>6, '0'+(c>>3)&7, '0'+c&7)
		}
		i = i + 1
	}
	return append(b, '"')
}

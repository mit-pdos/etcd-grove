// Package jsoncodec holds the JSON syntax a generated encoding/json codec (jsongen.py, in the
// repository that keeps this module) and a model of encoding/json share: the scanner that
// finds where a JSON value ends in a byte stream (what the model's Decoder uses to frame values,
// and Unmarshal to validate), and the helpers the generated encoders and decoders call.
//
// A model of encoding/json cannot import this package (a standard-library package cannot import a
// module's); it gets Scan through the program's registered codec (json.SetCodec).
//
// The scanner (Scan, Valid, ValueEnd) is all of JSON's syntax, as Go 1.27.3's encoding/json
// scans it: whitespace, numbers, literals, strings with escape sequences and any bytes from 0x20
// up (encoding/json accepts invalid UTF-8), nesting up to encoding/json's depth limit, and every
// syntax error. It never panics.
//
// The encoders write every string as real encoding/json does (AppendString: its escapes, U+FFFD for
// invalid UTF-8). The decoders decode every string as real encoding/json does (Str, unquote: its
// escape sequences, UTF-16 surrogate pairs, U+FFFD for an unpaired surrogate and for each byte of
// invalid UTF-8), and match a member's key with a struct field's name as it does (exact, then
// FoldEq: strings.EqualFold). Where a function leaves what is modelled (a ",string" field's string
// with an escape sequence; a MarshalJSON output with an escape, a non-ASCII byte or '<', '>', '&')
// it calls Stuck (not modelled: no behavior, below): the model is then stricter than Go, never
// more permissive, and a proof must show such inputs never reach them.
//
// The trusted claim: these functions are real encoding/json's (Go 1.27.3) where they return;
// tested against real encoding/json by jsoncodec_test.go and by each generated codec's test
// (json_gen_test.go).
package jsoncodec

import "strings"

// Scan's results.
const (
	// Done: b starts with a complete JSON value (after whitespace), which ends at n.
	Done uint64 = 0
	// More: b is whitespace, or a proper prefix of a value: more bytes are needed.
	More uint64 = 1
	// Bad: b does not start with a JSON value (a syntax error).
	Bad uint64 = 2
)

// MaxDepth is the deepest nesting of arrays and objects (real encoding/json's limit: deeper
// is a syntax error).
const MaxDepth = 10000

// IsSpace reports whether c is JSON whitespace.
func IsSpace(c byte) bool {
	return c == ' ' || c == '\t' || c == '\n' || c == '\r'
}

// SkipSpace returns the index of the first byte of b at or after i that is not whitespace (or
// len(b)).
func SkipSpace(b []byte, i uint64) uint64 {
	j := i
	for j < uint64(len(b)) && IsSpace(b[j]) {
		j++
	}
	return j
}

func isDigit(c byte) bool {
	return '0' <= c && c <= '9'
}

// isHex reports whether c is a hexadecimal digit.
func isHex(c byte) bool {
	return isDigit(c) || ('a' <= c && c <= 'f') || ('A' <= c && c <= 'F')
}

// scanString scans the string whose opening quote is at b[i]: (Done, end after the closing
// quote), More, or Bad (a control byte, or an escape JSON does not have). Any other byte is
// accepted (real encoding/json accepts invalid UTF-8 in a string).
func scanString(b []byte, i uint64) (uint64, uint64) {
	j := i + 1
	for j < uint64(len(b)) {
		c := b[j]
		if c == '"' {
			return Done, j + 1
		}
		if c < 0x20 {
			return Bad, j
		}
		if c == '\\' {
			if j+1 >= uint64(len(b)) {
				return More, j
			}
			e := b[j+1]
			if e == 'u' {
				k := j + 2
				for k < j+6 {
					if k >= uint64(len(b)) {
						return More, k
					}
					if !isHex(b[k]) {
						return Bad, k
					}
					k++
				}
				j = k
				continue
			}
			if e == '"' || e == '\\' || e == '/' || e == 'b' || e == 'f' || e == 'n' || e == 'r' || e == 't' {
				j = j + 2
				continue
			}
			return Bad, j
		}
		j++
	}
	return More, j
}

// scanDigits returns the index after the digits of b starting at i.
func scanDigits(b []byte, i uint64) uint64 {
	j := i
	for j < uint64(len(b)) && isDigit(b[j]) {
		j++
	}
	return j
}

// scanNumber scans the number starting at b[i] ('-' or a digit). A number ends at the first
// byte that cannot continue it; at the end of b it is complete only if eof (else More), and a
// number cut short at the end of b is More, never Bad.
func scanNumber(b []byte, i uint64, eof bool) (uint64, uint64) {
	n := uint64(len(b))
	j := i
	if b[j] == '-' {
		j++
		if j == n {
			return More, j
		}
		if !isDigit(b[j]) {
			return Bad, j
		}
	}
	if b[j] == '0' {
		j++
	} else {
		j = scanDigits(b, j)
	}
	if j == n {
		if eof {
			return Done, j
		}
		return More, j
	}
	if b[j] == '.' {
		j++
		if j == n {
			return More, j
		}
		if !isDigit(b[j]) {
			return Bad, j
		}
		j = scanDigits(b, j)
		if j == n {
			if eof {
				return Done, j
			}
			return More, j
		}
	}
	if b[j] == 'e' || b[j] == 'E' {
		j++
		if j < n && (b[j] == '+' || b[j] == '-') {
			j++
		}
		if j == n {
			return More, j
		}
		if !isDigit(b[j]) {
			return Bad, j
		}
		j = scanDigits(b, j)
		if j == n {
			if eof {
				return Done, j
			}
			return More, j
		}
	}
	return Done, j
}

// scanLiteral scans the literal lit (true, false, null) expected at b[i].
func scanLiteral(b []byte, i uint64, lit string) (uint64, uint64) {
	j := uint64(0)
	for j < uint64(len(lit)) {
		if i+j == uint64(len(b)) {
			return More, i + j
		}
		if b[i+j] != lit[j] {
			return Bad, i + j
		}
		j++
	}
	return Done, i + j
}

// scanScalar scans the value starting at b[i], a byte that is not whitespace, when it is not an
// array or an object.
func scanScalar(b []byte, i uint64, eof bool) (uint64, uint64) {
	c := b[i]
	if c == '"' {
		return scanString(b, i)
	}
	if c == '-' || isDigit(c) {
		return scanNumber(b, i, eof)
	}
	if c == 't' {
		return scanLiteral(b, i, "true")
	}
	if c == 'f' {
		return scanLiteral(b, i, "false")
	}
	if c == 'n' {
		return scanLiteral(b, i, "null")
	}
	return Bad, i
}

// Scan finds the end of the JSON value at the start of b (leading whitespace allowed):
// (Done, n) if b[:n] is whitespace followed by one complete value (an array, object, string or
// literal ends at its last byte; a number at the first byte that cannot continue it, or at the
// end of b if eof); (More, _) if b is whitespace or a proper prefix of a value (more bytes are
// needed; at eof the caller treats this as an unexpected end); (Bad, _) on a syntax error. It
// does not look past the value's end. Nesting deeper than MaxDepth is a syntax error.
func Scan(b []byte, eof bool) (uint64, uint64) {
	n := uint64(len(b))
	// stack: the open containers, '[' or '{'
	var stack []byte
	i := SkipSpace(b, 0)
	if i == n {
		return More, i
	}
	// state 0: a value is expected; 1: after a value; 2: an object key is expected
	// (after '{' when empty is allowed, or after ','); 3: after a key, ':' is expected
	state := uint64(0)
	// emptyOK: '}' or ']' may close the container here (right after its opening)
	emptyOK := false
	for {
		i = SkipSpace(b, i)
		if i == n {
			return More, i
		}
		c := b[i]
		if state == 0 {
			if c == '[' || c == '{' {
				if uint64(len(stack)) >= MaxDepth {
					return Bad, i
				}
				stack = append(stack, c)
				i++
				emptyOK = true
				if c == '{' {
					state = 2
				}
				continue
			}
			if c == ']' && emptyOK && stack[len(stack)-1] == '[' {
				stack = stack[:len(stack)-1]
				i++
				emptyOK = false
				if len(stack) == 0 {
					return Done, i
				}
				state = 1
				continue
			}
			// a number inside a container is complete only when a byte follows it
			st, j := scanScalar(b, i, eof && len(stack) == 0)
			if st != Done {
				return st, j
			}
			i = j
			emptyOK = false
			if len(stack) == 0 {
				return Done, i
			}
			state = 1
			continue
		}
		if state == 1 {
			top := stack[len(stack)-1]
			if c == ',' {
				i++
				if top == '{' {
					state = 2
				} else {
					state = 0
				}
				continue
			}
			if (c == ']' && top == '[') || (c == '}' && top == '{') {
				stack = stack[:len(stack)-1]
				i++
				if len(stack) == 0 {
					return Done, i
				}
				continue
			}
			return Bad, i
		}
		if state == 2 {
			if c == '}' && emptyOK {
				stack = stack[:len(stack)-1]
				i++
				emptyOK = false
				if len(stack) == 0 {
					return Done, i
				}
				state = 1
				continue
			}
			if c != '"' {
				return Bad, i
			}
			st, j := scanString(b, i)
			if st != Done {
				return st, j
			}
			i = j
			emptyOK = false
			state = 3
			continue
		}
		// state 3
		if c != ':' {
			return Bad, i
		}
		i++
		state = 0
	}
}

// Valid reports whether b is one JSON value with optional whitespace around it (encoding/json's
// Valid).
func Valid(b []byte) bool {
	st, n := Scan(b, true)
	if st != Done {
		return false
	}
	return SkipSpace(b, n) == uint64(len(b))
}

// ValueEnd returns the end of the value that starts at b[i] (after whitespace), for b[i:]
// starting with a complete value (as in the codec's decoders, whose input is valid): Scan's end,
// relative to b. It panics if there is none.
func ValueEnd(b []byte, i uint64) uint64 {
	st, n := Scan(b[i:], true)
	if st != Done {
		panic("jsoncodec: no complete value")
	}
	return i + n
}

// Nesting returns the deepest nesting of arrays and objects in b, a valid JSON text (0 for a
// scalar): the generated encoders add it to the depth a raw value is written at, against
// MaxDepth, as real encoding/json's encoder counts its nesting across a RawMessage.
func Nesting(b []byte) uint64 {
	depth := uint64(0)
	max := uint64(0)
	inStr := false
	i := 0
	for i < len(b) {
		c := b[i]
		if inStr {
			if c == '\\' {
				i++
			} else if c == '"' {
				inStr = false
			}
		} else if c == '"' {
			inStr = true
		} else if c == '[' || c == '{' {
			depth++
			if depth > max {
				max = depth
			}
		} else if c == ']' || c == '}' {
			depth--
		}
		i++
	}
	return max
}

// ---------------------------------------------------------------------------------------------
// Encoding (the generated encoders' helpers)

// Error is the error the generated codec returns: a decoding error that real encoding/json
// reports (a JSON value of the wrong kind for its Go type, a number out of range, ...), or a
// MarshalJSON / UnmarshalJSON method's error, or invalid output of a MarshalJSON method. Only
// whether there is an error is modeled, not its message or type.
type Error struct {
	Msg string
}

func (e *Error) Error() string {
	return "json: " + e.Msg
}

// Stuck is the model's not-modelled point (MODEL: not in Go's encoding/json; models/README.md, "Not modelled:
// stuck"): where the model does not model Go's encoding/json's behavior it calls Stuck (after a comment
// `MODEL: not modelled (stuck): ...`), which has no behavior. Its Lean model is Perennial's
// internal/gomodel.Stuck, `Panic "not modelled"`: a stuck panic, which no recover catches and no
// WP rule steps, so a proof of the program shows that it never gets here. Not a value panic, which
// a program could recover and so observe a behavior Go's encoding/json does not have; not a bare `select {}`,
// whose WP has the precondition True and so would prove anything after it. Its Go body blocks
// forever, which the tests detect (models/internal/stuck).
//
// Exported for the codecs jsongen.py generates (their not-modelled points: a type the codec does
// not know, decoding into an interface, ...), which call it. Lean: Net/Code/models_lab/jsoncodec.toml
// (trusted), Net/TrustedCode/models_lab/jsoncodec.lean.
func Stuck() {
	select {}
}

// AppendRaw appends s's bytes to b.
func AppendRaw(b []byte, s string) []byte {
	return append(b, s...)
}

// htmlByte: the bytes real encoding/json escapes in a string for HTML (<, >, &).
func htmlByte(c byte) bool {
	return c == '<' || c == '>' || c == '&'
}

// hexDigits are the digits of a \u escape, in lower case as real encoding/json writes them
// (jsonwire.appendEscapedUTF16).
const hexDigits = "0123456789abcdef"

// appendEscapedASCII appends the ASCII byte c (below 0x80) of a string's contents as real
// encoding/json writes it (jsonwire.AppendQuote with v1's EscapeForHTML; escapeASCII,
// appendEscapedASCII): '"' and '\\' after a backslash; \b, \f, \n, \r and \t; any other
// control byte (below 0x20) and '<', '>', '&' as \u00xx; every other byte as it is.
func appendEscapedASCII(b []byte, c byte) []byte {
	if c == '"' || c == '\\' {
		return append(b, '\\', c)
	}
	if c == '\b' {
		return append(b, '\\', 'b')
	}
	if c == '\f' {
		return append(b, '\\', 'f')
	}
	if c == '\n' {
		return append(b, '\\', 'n')
	}
	if c == '\r' {
		return append(b, '\\', 'r')
	}
	if c == '\t' {
		return append(b, '\\', 't')
	}
	if c < 0x20 || htmlByte(c) {
		return append(b, '\\', 'u', '0', '0', hexDigits[c>>4], hexDigits[c&0xf])
	}
	return append(b, c)
}

// seqLenOf is the length of the valid UTF-8 sequence that starts with the bytes c, c1, c2, c3
// (c of 0x80 or above; a byte past the end of the string is 0, which continues no sequence): 2, 3
// or 4, or 1 if none does. unicode/utf8's first/acceptRanges tables: no overlong form, no
// surrogate, nothing above U+10FFFF, nothing cut short.
func seqLenOf(c byte, c1 byte, c2 byte, c3 byte) uint64 {
	if c < 0xc2 || c > 0xf4 {
		return 1
	}
	// the second byte's range
	lo := byte(0x80)
	hi := byte(0xbf)
	if c == 0xe0 {
		lo = 0xa0
	} else if c == 0xed {
		hi = 0x9f
	} else if c == 0xf0 {
		lo = 0x90
	} else if c == 0xf4 {
		hi = 0x8f
	}
	if c1 < lo || c1 > hi {
		return 1
	}
	if c < 0xe0 {
		return 2
	}
	if c2 < 0x80 || c2 > 0xbf {
		return 1
	}
	if c < 0xf0 {
		return 3
	}
	if c3 < 0x80 || c3 > 0xbf {
		return 1
	}
	return 4
}

// seqLen is the length of the valid UTF-8 sequence starting at s[i], a byte of 0x80 or above:
// 2, 3 or 4, or 1 if no valid sequence starts there (seqLenOf). It is the size
// utf8.DecodeRuneInString(s[i:]) returns for such a byte (a size of 1 is its RuneError).
func seqLen(s string, i uint64) uint64 {
	n := uint64(len(s))
	c1 := byte(0)
	c2 := byte(0)
	c3 := byte(0)
	if i+1 < n {
		c1 = s[i+1]
	}
	if i+2 < n {
		c2 = s[i+2]
	}
	if i+3 < n {
		c3 = s[i+3]
	}
	return seqLenOf(s[i], c1, c2, c3)
}

// AppendString appends s as a JSON string, as real encoding/json writes a string
// (jsonwire.AppendQuote with v1's flags EscapeForHTML, EscapeForJS and AllowInvalidUTF8,
// internal/jsonwire/encode.go): in quotes, each ASCII byte as appendEscapedASCII writes it; each
// byte that starts no valid UTF-8 sequence replaced by U+FFFD (its three bytes); U+2028 and U+2029
// as \u2028 and \u2029; every other valid sequence as it is. It never panics.
func AppendString(b []byte, s string) []byte {
	out := append(b, '"')
	n := uint64(len(s))
	i := uint64(0)
	for i < n {
		c := s[i]
		if c < 0x80 {
			out = appendEscapedASCII(out, c)
			i++
			continue
		}
		k := seqLen(s, i)
		if k == 1 {
			out = append(out, "\ufffd"...)
		} else if k == 3 && c == 0xe2 && s[i+1] == 0x80 && s[i+2] == 0xa8 {
			out = append(out, "\\u2028"...)
		} else if k == 3 && c == 0xe2 && s[i+1] == 0x80 && s[i+2] == 0xa9 {
			out = append(out, "\\u2029"...)
		} else {
			out = append(out, s[i:i+k]...)
		}
		i += k
	}
	return append(out, '"')
}

// AppendUint appends x in decimal (strconv.AppendUint(b, x, 10)): the digits of x/10 (none if x
// is below 10), then x's last digit.
func AppendUint(b []byte, x uint64) []byte {
	if x >= 10 {
		b = AppendUint(b, x/10)
	}
	return append(b, byte('0'+x%10))
}

// AppendQuotedUint appends x in decimal in quotes (a field with the ",string" option).
func AppendQuotedUint(b []byte, x uint64) []byte {
	b1 := append(b, '"')
	b2 := AppendUint(b1, x)
	return append(b2, '"')
}

// AppendInt appends x in decimal, with a '-' if it is negative (strconv.AppendInt(b, x, 10)).
func AppendInt(b []byte, x int64) []byte {
	if x >= 0 {
		return AppendUint(b, uint64(x))
	}
	// the magnitude of x, also for the smallest int64
	m := uint64(-(x + 1)) + 1
	return AppendUint(append(b, '-'), m)
}

// AppendQuotedInt appends x in decimal in quotes (a field with the ",string" option).
func AppendQuotedInt(b []byte, x int64) []byte {
	b1 := append(b, '"')
	b2 := AppendInt(b1, x)
	return append(b2, '"')
}

// AppendBool appends true or false.
func AppendBool(b []byte, x bool) []byte {
	if x {
		return append(b, "true"...)
	}
	return append(b, "false"...)
}

// AppendCompact appends a MarshalJSON method's output raw as real encoding/json does: false
// (an error) if raw is not one valid JSON value; else raw without its whitespace outside strings.
// It is stuck (Stuck) if a string in raw has '<', '>', '&' (real encoding/json would escape them), an escape
// sequence or a non-ASCII byte (outside the model).
func AppendCompact(b []byte, raw []byte) ([]byte, bool) {
	if !Valid(raw) {
		return b, false
	}
	out := b
	inStr := false
	i := 0
	for i < len(raw) {
		c := raw[i]
		if inStr {
			if htmlByte(c) || c == '\\' || c >= 0x80 {
				Stuck() // MODEL: not modelled (stuck): json model: '<', '>', '&', an escape or a non-ASCII byte in a MarshalJSON string (outside the model)
			}
			if c == '"' {
				inStr = false
			}
			out = append(out, c)
		} else if !IsSpace(c) {
			if c == '"' {
				inStr = true
			}
			out = append(out, c)
		}
		i++
	}
	return out, true
}

// ---------------------------------------------------------------------------------------------
// Decoding (the generated decoders' helpers). Their input b is valid JSON (the model's
// Unmarshal and Decode validate it with Scan first), and i is at a value or at whitespace before
// one. A string they decode (a member's key, a string value) may be any (Str).

// At returns the index of the value at or after i (after whitespace) and its first byte.
func At(b []byte, i uint64) (uint64, byte) {
	j := SkipSpace(b, i)
	return j, b[j]
}

// Str returns the contents of the string whose opening quote is at b[i], decoded as real
// encoding/json decodes a string (unquote), and the index after its closing quote. A plain string
// (no escape sequence, no non-ASCII byte) is its bytes; any other goes to unquote. Every index it
// reads is checked (i < len(b)): it never panics, also on a string cut short (its contents up to
// the end of b, and len(b)+1).
func Str(b []byte, i uint64) (string, uint64) {
	j := i + 1
	for j < uint64(len(b)) && byteAt(b, j) != '"' {
		c := byteAt(b, j)
		if c == '\\' || c >= 0x80 {
			return unquote(b, i)
		}
		j++
	}
	return string(b[i+1 : j]), j + 1
}

// unquote decodes the string whose opening quote is at b[i] as real encoding/json does
// (jsonwire.AppendUnquote, with v1's AllowInvalidUTF8: Go 1.27.3's encoding/json is v2's with v1's
// options): each piece by unqStep, up to the closing quote; the decoded bytes and the index after
// the quote. Never panics (unqStep checks its indices).
func unquote(b []byte, i uint64) (string, uint64) {
	out := make([]byte, 0)
	j := i + 1
	for j < uint64(len(b)) && byteAt(b, j) != '"' {
		out, j = unqStep(out, b, j)
	}
	return string(out), j + 1
}

// unqStep appends the decoding of the piece of a string's contents at b[j] (j < len(b), b[j] not
// the closing quote) to out, and returns the index after the piece: an escape sequence (unqEsc), an
// ASCII byte as it is, a valid UTF-8 sequence as it is, a byte that starts none (seqLenAt) as
// U+FFFD (EF BF BD).
func unqStep(out []byte, b []byte, j uint64) ([]byte, uint64) {
	c := byteAt(b, j)
	if c == '\\' {
		return unqEsc(out, b, j)
	}
	if c < 0x80 {
		return append(out, c), j + 1
	}
	k := seqLenBytes(b, j)
	if k == 1 {
		return append(out, 0xef, 0xbf, 0xbd), j + 1
	}
	return append(out, b[j:j+k]...), j + k
}

// unqEsc decodes the escape sequence at b[j] (a backslash): \" \\ \/ as the byte, \b \f \n \r \t
// as the control byte, \uXXXX as the UTF-8 of its code point (appendRune), a high surrogate followed
// by \u and a low surrogate as the UTF-8 of the pair's code point, and any other surrogate escape
// (unpaired, or a high one followed by anything else) as U+FFFD, the escape after it decoded on
// its own (jsonwire.AppendUnquote: utf16.DecodeRune's RuneError, AllowInvalidUTF8). On what is not
// an escape sequence of JSON (not met in valid JSON; the scanner rejects it) it appends the
// backslash and goes on after it.
func unqEsc(out []byte, b []byte, j uint64) ([]byte, uint64) {
	if j+1 >= uint64(len(b)) {
		return append(out, '\\'), j + 1
	}
	e := byteAt(b, j+1)
	if e == '"' || e == '\\' || e == '/' {
		return append(out, e), j + 2
	}
	if e == 'b' {
		return append(out, '\b'), j + 2
	}
	if e == 'f' {
		return append(out, '\f'), j + 2
	}
	if e == 'n' {
		return append(out, '\n'), j + 2
	}
	if e == 'r' {
		return append(out, '\r'), j + 2
	}
	if e == 't' {
		return append(out, '\t'), j + 2
	}
	if e != 'u' {
		return append(out, '\\'), j + 1
	}
	v1, ok1 := hex4(b, j+2)
	if !ok1 {
		return append(out, '\\'), j + 1
	}
	if v1 < 0xd800 || v1 > 0xdfff {
		return appendRune(out, v1), j + 6
	}
	if v1 <= 0xdbff && j+7 < uint64(len(b)) && byteAt(b, j+6) == '\\' && byteAt(b, j+7) == 'u' {
		v2, ok2 := hex4(b, j+8)
		if ok2 && 0xdc00 <= v2 && v2 <= 0xdfff {
			return appendRune(out, 0x10000+(v1-0xd800)*1024+(v2-0xdc00)), j + 12
		}
	}
	return append(out, 0xef, 0xbf, 0xbd), j + 6
}

// hexVal is the value of the hexadecimal digit c (0 if c is not one).
func hexVal(c byte) uint64 {
	if isDigit(c) {
		return uint64(c - '0')
	}
	if 'a' <= c && c <= 'f' {
		return uint64(c-'a') + 10
	}
	if 'A' <= c && c <= 'F' {
		return uint64(c-'A') + 10
	}
	return 0
}

// hex4 is the value of the four hexadecimal digits at b[k:k+4], and whether there are four
// hexadecimal digits there (in b).
func hex4(b []byte, k uint64) (uint64, bool) {
	if k+4 > uint64(len(b)) {
		return 0, false
	}
	c0 := byteAt(b, k)
	c1 := byteAt(b, k+1)
	c2 := byteAt(b, k+2)
	c3 := byteAt(b, k+3)
	ok := isHex(c0) && isHex(c1) && isHex(c2) && isHex(c3)
	v := hexVal(c0)*4096 + hexVal(c1)*256 + hexVal(c2)*16 + hexVal(c3)
	return v, ok
}

// appendRune appends the UTF-8 encoding of the code point r (below 0x110000, not a surrogate) to
// out (utf8.AppendRune): one byte below 0x80, two below 0x800, three below 0x10000, else four.
func appendRune(out []byte, r uint64) []byte {
	if r < 0x80 {
		return append(out, byte(r))
	}
	if r < 0x800 {
		return append(out, byte(0xc0|(r>>6)), byte(0x80|(r&0x3f)))
	}
	if r < 0x10000 {
		return append(out, byte(0xe0|(r>>12)), byte(0x80|((r>>6)&0x3f)), byte(0x80|(r&0x3f)))
	}
	return append(out, byte(0xf0|(r>>18)), byte(0x80|((r>>12)&0x3f)), byte(0x80|((r>>6)&0x3f)),
		byte(0x80|(r&0x3f)))
}

// seqLenBytes is seqLen on bytes: the length of the valid UTF-8 sequence starting at b[i] (a byte
// of 0x80 or above), 2, 3 or 4, or 1 if none does (seqLenOf; a byte past the end of b is 0,
// byteAt).
func seqLenBytes(b []byte, i uint64) uint64 {
	return seqLenOf(byteAt(b, i), byteAt(b, i+1), byteAt(b, i+2), byteAt(b, i+3))
}

// byteAt is b[k], or 0 past the end of b.
func byteAt(b []byte, k uint64) byte {
	if k < uint64(len(b)) {
		return b[k]
	}
	return 0
}

// Member reads an object member's key at or after i (after whitespace; b[i..] is `"key" :`):
// the key and the index after the ':'.
func Member(b []byte, i uint64) (string, uint64) {
	j := SkipSpace(b, i)
	k, e := Str(b, j)
	e2 := SkipSpace(b, e)
	return k, e2 + 1
}

// Next is called after an object member's or array element's value, at or before the next ','
// or the closing bracket: (true, the index after ',') if another follows, (false, the index
// after the bracket) otherwise.
func Next(b []byte, i uint64) (bool, uint64) {
	j := SkipSpace(b, i)
	return b[j] == ',', j + 1
}

// Empty reports whether the array or object whose opening bracket is at b[i] is empty, and the
// index after its closing bracket if so (else after the opening one).
func Empty(b []byte, i uint64) (bool, uint64) {
	j := SkipSpace(b, i+1)
	if b[j] == ']' || b[j] == '}' {
		return true, j + 1
	}
	return false, i + 1
}

// FoldEq reports whether k and name are equal under Unicode simple case folding
// (strings.EqualFold): how real encoding/json matches an object key with a struct field's name
// when no field's name is exactly the key (Go 1.27.3: v2's structField.matchFoldedName with v1's
// MatchCaseSensitiveDelimiter, i.e. strings.EqualFold; the generated decoders try the fields
// breadth-first, as its byFoldedName lists them).
func FoldEq(k string, name string) bool {
	return strings.EqualFold(k, name)
}

// Digits parses b[i:j] as a decimal unsigned integer of at most max: (x, true), or false if it
// is empty, has a byte other than a digit, or is above max (real encoding/json's
// strconv.ParseUint(s, 10, bits) and range check for an unsigned field).
func Digits(b []byte, i uint64, j uint64, max uint64) (uint64, bool) {
	if i >= j {
		return 0, false
	}
	x := uint64(0)
	k := i
	for k < j {
		c := b[k]
		if !isDigit(c) {
			return 0, false
		}
		d := uint64(c - '0')
		if x > (max-d)/10 {
			return 0, false
		}
		x = x*10 + d
		k++
	}
	return x, true
}

// A scalar decoder's status: Set (the value decoded; store it), Keep (null: the target is left
// unchanged, as real encoding/json leaves it), TypeErr (a value of the wrong kind or out of
// range: real encoding/json records an error, leaves the target unchanged, and goes on).
const (
	Set     uint64 = 0
	Keep    uint64 = 1
	TypeErr uint64 = 2
)

// Uint decodes the value at or after i into an unsigned integer of at most max (max >= 9): a
// number with no sign, fraction or exponent, in range. It returns the number, the status and the
// index after the value.
func Uint(b []byte, i uint64, max uint64) (uint64, uint64, uint64) {
	j, c := At(b, i)
	k := ValueEnd(b, j)
	if c == 'n' {
		return 0, Keep, k
	}
	if !isDigit(c) {
		return 0, TypeErr, k
	}
	x, ok := Digits(b, j, k, max)
	if !ok {
		return 0, TypeErr, k
	}
	return x, Set, k
}

// QuotedUint decodes the value at or after i into an unsigned integer field tagged ",string": a
// string of decimal digits (leading zeros allowed) in range; null and the string "null" leave
// the field unchanged.
func QuotedUint(b []byte, i uint64, max uint64) (uint64, uint64, uint64) {
	j, c := At(b, i)
	k := ValueEnd(b, j)
	if c == 'n' {
		return 0, Keep, k
	}
	if c != '"' {
		return 0, TypeErr, k
	}
	noEscape(b, j+1, k-1)
	if k-j == 6 && b[j+1] == 'n' && b[j+2] == 'u' && b[j+3] == 'l' && b[j+4] == 'l' {
		return 0, Keep, k
	}
	x, ok := Digits(b, j+1, k-1, max)
	if !ok {
		return 0, TypeErr, k
	}
	return x, Set, k
}

// noEscape is stuck (Stuck) if b[i:j] (a string's contents) has an escape sequence: real encoding/json
// unescapes a ",string" field's string before parsing it (an escaped digit is a digit), which the
// model does not.
func noEscape(b []byte, i uint64, j uint64) {
	k := i
	for k < j {
		if b[k] == '\\' {
			Stuck() // MODEL: not modelled (stuck): json model: an escape sequence in a ",string" field's string (outside the model's plain subset)
		}
		k++
	}
}

// Int decodes the value at or after i into a signed integer in [-max-1, max] (max >= 9; max+1 a
// power of two): a number with no fraction or exponent, '-' allowed. It returns the number, the
// status and the index after the value.
func Int(b []byte, i uint64, max uint64) (int64, uint64, uint64) {
	j, c := At(b, i)
	k := ValueEnd(b, j)
	if c == 'n' {
		return 0, Keep, k
	}
	return signed(b, j, k, max, false), statusOf(b, j, k, max, false), k
}

// QuotedInt decodes the value at or after i into a signed integer field tagged ",string": a
// string holding an optional sign ('+' or '-') and decimal digits (leading zeros allowed), in
// range (strconv.ParseInt(s, 10, bits)); null and the string "null" leave the field unchanged.
func QuotedInt(b []byte, i uint64, max uint64) (int64, uint64, uint64) {
	j, c := At(b, i)
	k := ValueEnd(b, j)
	if c == 'n' {
		return 0, Keep, k
	}
	if c != '"' {
		return 0, TypeErr, k
	}
	noEscape(b, j+1, k-1)
	if k-j == 6 && b[j+1] == 'n' && b[j+2] == 'u' && b[j+3] == 'l' && b[j+4] == 'l' {
		return 0, Keep, k
	}
	return signed(b, j+1, k-1, max, true), statusOf(b, j+1, k-1, max, true), k
}

// signedParts splits b[i:j] into its sign and digits: (negative, the index of the first digit,
// ok). A '-' is allowed; a '+' only if plus (strconv.ParseInt's syntax; a JSON number has none).
func signedParts(b []byte, i uint64, j uint64, plus bool) (bool, uint64, bool) {
	if i >= j {
		return false, i, false
	}
	if b[i] == '-' {
		return true, i + 1, true
	}
	if b[i] == '+' {
		return false, i + 1, plus
	}
	if !isDigit(b[i]) {
		return false, i, false
	}
	return false, i, true
}

// statusOf is Set if b[i:j] is a signed integer in [-max-1, max] (signedParts' syntax, then
// Digits), else TypeErr.
func statusOf(b []byte, i uint64, j uint64, max uint64, plus bool) uint64 {
	neg, d, ok := signedParts(b, i, j, plus)
	if !ok {
		return TypeErr
	}
	lim := max
	if neg {
		lim = max + 1
	}
	_, ok2 := Digits(b, d, j, lim)
	if !ok2 {
		return TypeErr
	}
	return Set
}

// signed is the value of b[i:j] when statusOf says Set (else 0).
func signed(b []byte, i uint64, j uint64, max uint64, plus bool) int64 {
	neg, d, ok := signedParts(b, i, j, plus)
	if !ok {
		return 0
	}
	lim := max
	if neg {
		lim = max + 1
	}
	m, ok2 := Digits(b, d, j, lim)
	if !ok2 {
		return 0
	}
	if neg {
		// -m, also for m = max+1 (the smallest value)
		return -int64(m-1) - 1
	}
	return int64(m)
}

// String decodes the value at or after i into a string.
func String(b []byte, i uint64) (string, uint64, uint64) {
	j, c := At(b, i)
	if c == '"' {
		s, k := Str(b, j)
		return s, Set, k
	}
	k := ValueEnd(b, j)
	if c == 'n' {
		return "", Keep, k
	}
	return "", TypeErr, k
}

// Bool decodes the value at or after i into a bool.
func Bool(b []byte, i uint64) (bool, uint64, uint64) {
	j, c := At(b, i)
	k := ValueEnd(b, j)
	if c == 't' {
		return true, Set, k
	}
	if c == 'f' {
		return false, Set, k
	}
	if c == 'n' {
		return false, Keep, k
	}
	return false, TypeErr, k
}

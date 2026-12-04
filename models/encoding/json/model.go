// MODEL: this file is the model's own (not in Go's encoding/json).
//
// Package json here is a model of Go 1.27.3's encoding/json (models/README.md): the package as
// the toolchain builds it by default (GOEXPERIMENT jsonv2 on: the v2_*.go files, the v1 API over
// encoding/json/v2), with every exported name kept and Go's code wherever it does not use
// reflection or encoding/json/v2 and encoding/json/jsontext (the error types, Number, HTMLEscape,
// the docs); the places changed are marked MODEL.
//
// The claim (trusted): every behavior of Go's encoding/json, as the program observes it, is a
// behavior of this model, for a program whose codec (below) covers its types. Where the model
// does not model Go's behavior it calls stuck, which has no behavior (below; models/README.md,
// "Not modelled: stuck"), so that a proof of the program shows it never gets there. Observed means: the values
// returned and stored (only whether an error is nil, and the identity of io.EOF and
// io.ErrUnexpectedEOF from a Decoder, not an error's type or message), the bytes written to an
// Encoder's writer and how they are split into Write calls, and the Read calls a Decoder makes
// (each one's buffer length, and when it is made), for readers on which a Read after io.EOF
// returns io.EOF again and changes nothing (net.Conn, files, strings and bytes readers): the
// real Decoder may call Read once more after io.EOF than the model (a number completed by the end
// of the stream inside an unfinished array or object).
//
// What replaces reflection is, for a value whose type has them, the methods jsongen emits into the
// type's own package (the per-type dispatch, below), for a pointer to a *T or to a slice of T or *T
// where *T has them, reflect's pointer and slice operations around them (the element dispatch,
// below), and otherwise a Codec, which the program
// registers (SetCodec), generated for the program's types by models/json/jsongen.py (the trusted generator; its core jsongen_core.py says,
// per kind of type, which of encoding/json's rules it reproduces, with citations):
//   - Marshal: the encoding of a value of one of the program's types (or a pointer to one, or a
//     basic value, or nil), as encoding/json writes it; another value is stuck.
//   - Unmarshal: decoding one valid JSON value into a pointer to one of the program's types, as
//     encoding/json decodes it; a value outside the codec's subset (a string with an escape
//     sequence, an array into a non-nil slice, a value into an any) is stuck.
//   - Scan: the JSON scanner (models.lab/jsoncodec.Scan, tested against encoding/json): where the
//     JSON value at the start of a byte slice ends, or that more bytes are needed, or a syntax
//     error. A standard-library package cannot import the module that holds it, so it comes with
//     the codec.
//
// The Decoder (v2_stream.go) reads as Go's does over encoding/json/jsontext's decoder: the same
// buffer (64 bytes at first, grown and compacted by jsontext's rules, so every Read asks for the
// same length at the same point), the same top-level framing of a stream of values (whitespace
// between them, none needed after an array, object, string or literal, io.EOF at the end of the
// stream with only whitespace left, io.ErrUnexpectedEOF inside a value, the reader's own error
// otherwise; every such error sticky). The Encoder writes each value's encoding and a newline in
// one Write, a write error sticky (Go's).
//
// Not modelled (stuck): MarshalIndent, Indent, Compact, Encoder.SetIndent with a non-empty
// prefix or indent, Decoder.Token, Decoder.More, Decoder.DisallowUnknownFields, encoding/json/v2's
// options (DefaultOptionsV1, ...), and every type and value outside the codec's subset. Not part
// of the model: RawMessage's methods other than MarshalJSON and UnmarshalJSON (the real
// RawMessage is an alias of encoding/json/jsontext.Value: reflection on a RawMessage, fmt's %T
// among it, sees another type), Number's MarshalJSONTo and UnmarshalJSONFrom.
package json

import (
	"reflect"
	"sync"
)

// Codec is the model's stand-in for reflection: a program's generated functions (not in Go's
// encoding/json; models/json/jsongen.py writes them and their registration, RegisterJSON).
type Codec struct {
	// Marshal is encoding/json's Marshal for the program's types.
	Marshal func(v any) ([]byte, error)
	// Unmarshal is encoding/json's Unmarshal for the program's types, of data that is one valid
	// JSON value with whitespace around it.
	Unmarshal func(data []byte, v any) error
	// Scan is models.lab/jsoncodec.Scan: (0, n) if b starts with one complete JSON value ending at
	// n (whitespace before it; a number is complete at the first byte that cannot continue it, or
	// at the end of b if eof), (1, _) if b is whitespace or a proper prefix of a value, (2, _) on a
	// syntax error (nesting deeper than 10000 among them).
	Scan func(b []byte, eof bool) (uint64, uint64)
}

// stuck is the model's not-modelled point (MODEL: not in Go's encoding/json; models/README.md, "Not modelled:
// stuck"): where the model does not model Go's encoding/json's behavior it calls stuck (after a comment
// `MODEL: not modelled (stuck): ...`), which has no behavior. Its Lean model is Perennial's
// internal/gomodel.Stuck, `Panic "not modelled"`: a stuck panic, which no recover catches and no
// WP rule steps, so a proof of the program shows that it never gets here. Not a value panic, which
// a program could recover and so observe a behavior Go's encoding/json does not have; not a bare `select {}`,
// whose WP has the precondition True and so would prove anything after it. Its Go body blocks
// forever, which the tests detect (models/internal/stuck). Lean: Code/encoding/json.toml: trusted; TrustedCode/encoding/json.lean.
func stuck() {
	select {}
}

var codecMu sync.Mutex
var codec *Codec

// SetCodec registers the program's codec (generated by jsongen.py). A second registration
// is not modelled (stuck): a program has one codec, for all its types.
func SetCodec(c *Codec) {
	codecMu.Lock()
	if codec != nil {
		codecMu.Unlock()
		stuck() // MODEL: not modelled (stuck): encoding/json model: a second codec registered
	}
	codec = c
	codecMu.Unlock()
}

// The per-type dispatch (MODEL: not in Go's encoding/json). jsongen's same-package mode
// (models/json/jsongen_core.py, "THE SAME-PACKAGE METHODS") emits these methods into a named type's
// own package, in a model build only (build tag goose or netmodel, through goose's -overlay): on T,
// JSONModelMarshal, and on *T, JSONModelMarshalPtr and JSONModelUnmarshal, each encoding/json's
// Marshal or Unmarshal for a value of type exactly T or *T (any other dynamic type, which can have
// the methods only by promotion through embedding, is not modelled: stuck). Marshal, Unmarshal,
// Encoder.Encode and Decoder.Decode call a value's method when its dynamic type has one, and the
// registered codec otherwise (nil and the program's unnamed types). The names are reserved: no
// code other than the generated files declares or calls them (the gates).
type modelMarshalerPtr interface {
	JSONModelMarshalPtr(v any) ([]byte, error)
}

type modelMarshaler interface {
	JSONModelMarshal(v any) ([]byte, error)
}

type modelUnmarshaler interface {
	JSONModelUnmarshal(data []byte, v any) error
}

// modelElem is the method set of a *T the element dispatch below goes through: JSONModelUnmarshal
// and JSONModelScan, jsongen's scanner method beside it (models.lab/jsoncodec.Scan, which a
// standard-library package cannot import, as Codec.Scan), so that no codec need be registered.
type modelElem interface {
	JSONModelUnmarshal(data []byte, v any) error
	JSONModelScan(b []byte, eof bool) (uint64, uint64)
}

// The element dispatch (MODEL: not in Go's encoding/json, which decodes every type by reflection:
// encoding/json/v2's arshalers, `v2/arshal_default.go`). Unmarshal and Decoder.Decode of a v with
// no JSONModelUnmarshal of its own, but a pointer to a *T or to a slice of T or of *T (any slice
// type, named or not, an unnamed *T) where *T has the generated methods (modelElem), decode as Go's
// reflection does, through reflect's New, Zero, Set and the slice methods, and call *T's
// JSONModelUnmarshal for each T: for those shapes the generated methods are the decoding of T, and
// the rest is encoding/json/v2's pointer and slice arshalers under the v1 options
// (DefaultOptionsV1: MergeWithLegacySemantics, ReportErrorsWithLegacySemantics), transcribed:
//   - the whole value is checked first (`v2/arshal.go`:454-464 unmarshalDecode: in legacy semantics
//     the next value is validated before anything is decoded): a syntax error leaves *v as it was;
//     before that, a nil v is an error (`v2/arshal.go`:448-450);
//   - a pointer *T (makePointerArshaler, `v2/arshal_default.go`:1755-1781): null sets it to nil;
//     else a nil one is set to a new T (reflect.New), and the value decoded into its pointee, the
//     existing one's or the new one's (merging, as *T's own Unmarshal does);
//   - a slice (makeSliceArshaler, `v2/arshal_default.go`:1541-1608): null sets it to nil; a value
//     that is not an array is an error and leaves it; an array: the length set to the capacity,
//     each element decoded in place at index i (elements in the old capacity decoded into as they
//     are, MergeWithLegacySemantics: none zeroed), the slice grown by reflect.Value.Grow(1) when
//     i reaches the capacity and its length set to the new capacity; the length then set to the
//     number of elements, or, for none, the slice set to a new empty one (reflect.MakeSlice(t, 0,
//     0), Go's emptySlice); an element's error is kept (the first one) and decoding goes on (an
//     element's error is never fatal: the input is valid, isFatalError, `v2/errors.go`:62-65);
//   - an element *T as a pointer above; an element T decoded by *T's JSONModelUnmarshal at a new
//     *T holding a copy of the element, the result (or what an error left) copied back (reflect's
//     Value.Addr, which would give the element's own address, is not in Perennial's reflect model).
// Every other shape goes on as before (a codec, or stuck). Observably different from Go only as the
// generated methods are (jsongen_core.py, WHERE THE CLAIM STOPS: error values), and for an element
// T, the address the element is decoded at (an UnmarshalJSON method of T's closure that keeps its
// receiver sees the copy's, not the slice's): lift when Perennial's Value.Addr is modelled (decode
// at sv.Index(i).Addr() in place).

// elemCodec returns a new *T as a modelElem if *T has the generated methods.
func elemCodec(t reflect.Type) (modelElem, bool) {
	m, ok := reflect.New(t).Interface().(modelElem)
	return m, ok
}

// ptrCodec reports, for t a pointer type, whether it is an unnamed *T whose methods are modelElem's,
// and returns a new *T as a modelElem (a named pointer type has no methods).
func ptrCodec(t reflect.Type) (modelElem, bool) {
	if t.Kind() != reflect.Pointer {
		return nil, false
	}
	if _, ok := reflect.Zero(t).Interface().(modelElem); !ok {
		return nil, false
	}
	return elemCodec(t.Elem())
}

// validBy is valid over the scanner of a *T (modelElem.JSONModelScan).
func validBy(m modelElem, data []byte) bool {
	st, n := m.JSONModelScan(data, true)
	if st != scanDone {
		return false
	}
	return skipSpace(data[n:]) == len(data)-int(n)
}

// unmarshalElems is the element dispatch (above) of Unmarshal and Decoder.Decode: it reports
// whether v is of a shape it decodes, and if so the decoding's error.
func unmarshalElems(data []byte, v any) (bool, error) {
	if v == nil {
		return false, nil
	}
	rv := reflect.ValueOf(v)
	if rv.Kind() != reflect.Pointer {
		return false, nil
	}
	t := rv.Type().Elem()
	var m modelElem
	var ok bool
	elemPtr := false
	switch t.Kind() {
	case reflect.Pointer:
		m, ok = ptrCodec(t)
	case reflect.Slice:
		et := t.Elem()
		if et.Kind() == reflect.Pointer {
			elemPtr = true
			m, ok = ptrCodec(et)
		} else {
			m, ok = elemCodec(et)
		}
	}
	if !ok {
		return false, nil
	}
	if rv.IsNil() {
		return true, &InvalidUnmarshalError{Type: rv.Type()}
	}
	if !validBy(m, data) {
		return true, &SyntaxError{msg: "json: invalid JSON input"}
	}
	if t.Kind() == reflect.Pointer {
		return true, unmarshalPtr(rv.Elem(), data)
	}
	return true, unmarshalSlice(m, rv.Elem(), elemPtr, data)
}

// isNull reports whether data, one valid JSON value with whitespace around it, is null.
func isNull(data []byte) bool {
	return data[skipSpace(data)] == 'n'
}

// unmarshalPtr decodes data (valid) into pv, a settable *T whose type is modelElem's
// (makePointerArshaler).
func unmarshalPtr(pv reflect.Value, data []byte) error {
	if isNull(data) {
		pv.Set(reflect.Zero(pv.Type()))
		return nil
	}
	if pv.IsNil() {
		pv.Set(reflect.New(pv.Type().Elem()))
	}
	p := pv.Interface()
	return p.(modelElem).JSONModelUnmarshal(data, p)
}

// unmarshalElem decodes data (valid) into ev, a settable element: a *T (elemPtr) as unmarshalPtr,
// else a T through a new *T holding a copy of it.
func unmarshalElem(ev reflect.Value, elemPtr bool, data []byte) error {
	if elemPtr {
		return unmarshalPtr(ev, data)
	}
	q := reflect.New(ev.Type())
	q.Elem().Set(ev)
	p := q.Interface()
	err := p.(modelElem).JSONModelUnmarshal(data, p)
	ev.Set(q.Elem())
	return err
}

// unmarshalSlice decodes data (valid) into sv, a settable slice of T or *T, m a *T's methods
// (makeSliceArshaler).
func unmarshalSlice(m modelElem, sv reflect.Value, elemPtr bool, data []byte) error {
	i := skipSpace(data)
	c := data[i]
	if c == 'n' {
		sv.Set(reflect.Zero(sv.Type()))
		return nil
	}
	if c != '[' {
		return &UnmarshalTypeError{Value: jsonKind(c), Type: sv.Type()}
	}
	k := i + 1
	k += skipSpace(data[k:])
	capacity := sv.Cap()
	if capacity > 0 {
		sv.SetLen(capacity)
	}
	n := 0
	var first error
	if data[k] != ']' {
		for {
			st, e := m.JSONModelScan(data[k:], true)
			if st != scanDone {
				stuck() // MODEL: not modelled (stuck): encoding/json model: an element the scanner does not take whole (the array was valid: unreachable)
			}
			end := k + int(e)
			if n == capacity {
				sv.Grow(1)
				capacity = sv.Cap()
				sv.SetLen(capacity)
			}
			err := unmarshalElem(sv.Index(n), elemPtr, data[k:end])
			n++
			if err != nil && first == nil {
				first = err
			}
			k = end + skipSpace(data[end:])
			if data[k] == ']' {
				break
			}
			k++ // the ',' between elements; the next element's whitespace goes with it
		}
	}
	if n == 0 {
		sv.Set(reflect.MakeSlice(sv.Type(), 0, 0))
	} else {
		sv.SetLen(n)
	}
	return first
}

// jsonKind is the UnmarshalTypeError's description of a JSON value of first byte c (not an array).
func jsonKind(c byte) string {
	switch c {
	case '{':
		return "object"
	case '"':
		return "string"
	case 't', 'f':
		return "bool"
	}
	return "number"
}

// marshalAny is Marshal: by v's own method if its dynamic type has one (JSONModelMarshalPtr first:
// a *T has both, and only that one is nil-safe), else by the registered codec.
func marshalAny(v any) ([]byte, error) {
	if m, ok := v.(modelMarshalerPtr); ok {
		return m.JSONModelMarshalPtr(v)
	}
	if m, ok := v.(modelMarshaler); ok {
		return m.JSONModelMarshal(v)
	}
	return getCodec().Marshal(v)
}

func getCodec() *Codec {
	codecMu.Lock()
	c := codec
	codecMu.Unlock()
	if c == nil {
		stuck() // MODEL: not modelled (stuck): encoding/json model: no codec registered (the program's generated codec registers it: RegisterJSON)
	}
	return c
}

// The scanner's results (jsoncodec's Done, More, Bad).
const (
	scanDone uint64 = 0
	scanMore uint64 = 1
)

func isSpace(c byte) bool {
	return c == ' ' || c == '\t' || c == '\n' || c == '\r'
}

// skipSpace returns the number of whitespace bytes at the start of b.
func skipSpace(b []byte) int {
	i := 0
	for i < len(b) && isSpace(b[i]) {
		i++
	}
	return i
}

// valid reports whether data is one JSON value with whitespace around it (Go's Valid).
func valid(c *Codec, data []byte) bool {
	st, n := c.Scan(data, true)
	if st != scanDone {
		return false
	}
	return skipSpace(data[n:]) == len(data)-int(n)
}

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
// no JSONModelUnmarshal, UnmarshalJSON or UnmarshalText of its own, but a pointer to a *T or to a
// slice of *T (any slice type, named or not; an unnamed *T) where *T has the generated methods
// (modelElem), decode as Go's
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
//   - an element *T as a pointer above.
// Every other shape goes on as before (a codec, or stuck); in particular
//   - a v with decoding methods of its own (a named slice type's UnmarshalJSON or UnmarshalText,
//     which Go calls first, makeMethodArshaler; encoding/json/v2's UnmarshalJSONFrom names
//     encoding/json/jsontext's Decoder, which no program of the model can: the 2026-12-04 review's
//     CX1, notes/axiom-review/json-model-2026-12-04.md);
//   - a slice of T (not *T): Go decodes each element in place, at sv.Index(i).Addr(), which
//     Perennial's reflect model lacks (Value.Addr); decoding at a copy differs observably (an
//     element pointing into itself, a panic recovered mid-element: CX2, CX3).
// Observably different from Go only as the generated methods are (jsongen_core.py, WHERE THE CLAIM
// STOPS: error values).

// textUnmarshaler is encoding.TextUnmarshaler's method set (the model imports no encoding).
type textUnmarshaler interface {
	UnmarshalText([]byte) error
}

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
	if _, ok := v.(Unmarshaler); ok {
		return false, nil
	}
	if _, ok := v.(textUnmarshaler); ok {
		return false, nil
	}
	rv := reflect.ValueOf(v)
	if rv.Kind() != reflect.Pointer {
		return false, nil
	}
	t := rv.Type().Elem()
	var m modelElem
	var ok bool
	switch t.Kind() {
	case reflect.Pointer:
		m, ok = ptrCodec(t)
	case reflect.Slice:
		m, ok = ptrCodec(t.Elem())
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
	return true, unmarshalSlice(m, rv.Elem(), data)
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

// unmarshalSlice decodes data (valid) into sv, a settable slice of *T, m a *T's methods
// (makeSliceArshaler).
func unmarshalSlice(m modelElem, sv reflect.Value, data []byte) error {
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
			err := unmarshalPtr(sv.Index(n), data[k:end])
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
// a *T has both, and only that one is nil-safe), else by the element dispatch (marshalElems: a
// slice of *T), else by the registered codec.
func marshalAny(v any) ([]byte, error) {
	if m, ok := v.(modelMarshalerPtr); ok {
		return m.JSONModelMarshalPtr(v)
	}
	if m, ok := v.(modelMarshaler); ok {
		return m.JSONModelMarshal(v)
	}
	if ok, b, err := marshalElems(v); ok {
		return b, err
	}
	return getCodec().Marshal(v)
}

// textMarshaler is encoding.TextMarshaler's method set (the model imports no encoding).
type textMarshaler interface {
	MarshalText() ([]byte, error)
}

// textAppender is encoding.TextAppender's method set, which encoding/json/v2 calls before
// MarshalText (`v2/arshal_methods.go`:204).
type textAppender interface {
	AppendText(b []byte) ([]byte, error)
}

// maxNesting is encoding/json's limit on the nesting of arrays and objects (jsontext's maxNestingDepth):
// a value nesting deeper is an error.
const maxNesting = 10000

// nesting returns the deepest nesting of arrays and objects in b, a valid JSON text (0 for a scalar).
// A copy of models.lab/jsoncodec.Nesting (a standard-library package cannot import that package).
func nesting(b []byte) uint64 {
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

// The element dispatch of Marshal (MODEL: not in Go's encoding/json, which encodes every type by
// reflection: encoding/json/v2's arshalers, `v2/arshal_default.go`; mit-pdos/etcd-grove#85, M1,
// coordinator-E's OK 7426660907). Marshal and Encoder.Encode of a v with no model method of its own
// (above), no MarshalJSON and no MarshalText, whose dynamic type is a slice (any slice type, named or
// not) of an unnamed *T where *T has the generated JSONModelMarshalPtr, encode as Go's reflection
// does, through reflect's TypeOf, Kind, Elem, Zero, ValueOf, Interface, IsNil, Len and Index, and *T's
// JSONModelMarshalPtr for each element: for that shape the generated method is the encoding of a
// *T (nil included: `null`), and the rest is encoding/json/v2's slice arshaler under the v1 options
// (makeSliceArshaler's marshal, `v2/arshal_default.go`:1477-1532, FormatNilSliceAsNull: v1's default),
// transcribed:
//   - a nil slice is `null`;
//   - otherwise `[`, each element's encoding in order, separated by `,`, then `]` (an empty
//     non-nil slice is `[]`): a nil element is `null`, written here without calling a method (Go's
//     pointer arshaler, makePointerArshaler, `v2/arshal_default.go`:1744-1745; calling *T's method on a nil *U that has it by
//     promotion through an embedded T would dereference nil: the test's []*Wrap{nil}), with no
//     whitespace (v1's Marshal and Encoder are compact; each
//     element's encoding is compact, as the generated method's is Marshal's);
//   - an element's error ends the encoding: Marshal returns an error (only its nil-ness is
//     observed, the model's claim) and no bytes;
//   - an element whose encoding nests maxNesting deep or more is not modelled (stuck): inside the
//     slice's `[` Go counts it one level deeper than the generated method, which counts from the top
//     (Go's error at a total nesting above maxNesting; notes/axiom-review/json-marshal-elems.md, CX1).
// A *T with JSONModelMarshalPtr only by promotion through an embedded field (a []*Wrap) is taken too,
// and its non-nil elements are stuck (the generated method's type check, as for a *Wrap alone).
// Every other shape goes on as before (a codec, or stuck); in particular a slice of T (not *T), a
// slice of a named pointer type (which has no methods), and a slice type with MarshalJSON,
// AppendText or MarshalText of its own (which Go calls first, makeMethodArshaler). Excluded from the
// model's claim: a slice type with v2's MarshalJSONTo, which names encoding/json/jsontext's Encoder,
// which no program of the model can import (the review's CX3).
// Evidence: models/internal/jsonpkgtest/dispatch_marshal_elems_test.go, against the real
// encoding/json (notes/json-model.md, "The marshal half").
func marshalElems(v any) (bool, []byte, error) {
	if v == nil {
		return false, nil, nil
	}
	if _, ok := v.(Marshaler); ok {
		return false, nil, nil
	}
	if _, ok := v.(textAppender); ok {
		return false, nil, nil
	}
	if _, ok := v.(textMarshaler); ok {
		return false, nil, nil
	}
	t := reflect.TypeOf(v)
	if t.Kind() != reflect.Slice {
		return false, nil, nil
	}
	et := t.Elem()
	if et.Kind() != reflect.Pointer {
		return false, nil, nil
	}
	if _, ok := reflect.Zero(et).Interface().(modelMarshalerPtr); !ok {
		return false, nil, nil
	}
	rv := reflect.ValueOf(v)
	if rv.IsNil() {
		return true, []byte("null"), nil
	}
	b := []byte("[")
	n := rv.Len()
	for i := 0; i < n; i++ {
		if i > 0 {
			b = append(b, ',')
		}
		ev := rv.Index(i)
		if ev.IsNil() {
			b = append(b, "null"...)
			continue
		}
		e := ev.Interface()
		eb, err := e.(modelMarshalerPtr).JSONModelMarshalPtr(e)
		if err != nil {
			return true, nil, err
		}
		if nesting(eb) >= maxNesting {
			stuck() // MODEL: not modelled (stuck): encoding/json model: a slice element nesting maxNesting deep (Go's depth error)
		}
		b = append(b, eb...)
	}
	b = append(b, ']')
	return true, b, nil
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

// decoderCodec uses a registered scanner for Decoder.readValue when present.
// Without a registration a generated *T supplies its own scanner. On that
// path Decode uses the returned Codec only for Scan, then dispatches to
// the same type's JSONModelUnmarshal after reading a complete value.
//
// Use a typed nil *T to scan. The generated method ignores the receiver,
// including when v itself is a typed nil. A promoted method, in contrast,
// would need to dereference the nil pointer to reach an embedded field.
// Stop there without inspecting the destination or calling user code. The
// guard covers only the generated scanner, never Read or unmarshaling.
func decoderCodec(v any) *Codec {
	codecMu.Lock()
	c := codec
	codecMu.Unlock()
	if c != nil {
		return c
	}
	if _, ok := v.(modelElem); !ok {
		stuck() // MODEL: not modelled (stuck): encoding/json model: no registered or same-package scanner
	}
	rv := reflect.ValueOf(v)
	if rv.Kind() != reflect.Pointer {
		stuck() // MODEL: not modelled (stuck): encoding/json model: promoted scanner on a non-pointer
	}
	m := reflect.Zero(rv.Type()).Interface().(modelElem)
	return &Codec{Scan: func(b []byte, eof bool) (uint64, uint64) {
		defer func() {
			if recover() != nil {
				stuck() // MODEL: not modelled (stuck): encoding/json model: promoted scanner on a pointer
			}
		}()
		return m.JSONModelScan(b, eof)
	}}
}

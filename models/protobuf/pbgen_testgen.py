"""pbgen's test generation (untrusted): pb_gen_test.go, the regression test generated beside each
codec, which checks the codec against the real google.golang.org/protobuf v1.36.12.

Untrusted (models/protobuf/pbgen_core.py's doc): the tests are evidence for the generator's claim, run per
schema (`go test` in the codec's package); a bug here weakens a test, it cannot make wrong code
accepted. What it checks: the derived fields against the messages' descriptors and Go structs
(TestProtoShapes); Marshal of random values (edge integers, nil and empty slices, nil elements,
nested nils, non-ASCII and invalid UTF-8, deep nesting) byte for byte and nil-or-not
(TestProtoMarshal); Unmarshal of real encodings of every type into every type, fresh and
pre-filled (TestProtoUnmarshal), of mutations of them (truncations, byte changes, unknown fields
of every wire type including nested groups, repeated and reordered fields, packed and unpacked
encodings, wrong wire types, overlong varints, bad field numbers, invalid UTF-8;
TestProtoMutations), of every field number with values of every wire type (TestProtoFields), at
and past the recursion limits (TestProtoDepth), error-or-not and, on success, the value (unknown
fields aside); the panics, and the codec blocking outside its types (TestProtoPanics). The counts of random values scale with the
environment variable PBGEN_TEST_SCALE (a float, default 1).
"""

from collections import deque

import pbgen_core
from pbgen_core import used_imports


def go_str(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


PR_KIND = {"int32": "Int32Kind", "int64": "Int64Kind", "uint32": "Uint32Kind", "uint64": "Uint64Kind",
           "sint32": "Sint32Kind", "sint64": "Sint64Kind", "bool": "BoolKind", "fixed32": "Fixed32Kind",
           "sfixed32": "Sfixed32Kind", "fixed64": "Fixed64Kind", "sfixed64": "Sfixed64Kind",
           "string": "StringKind", "bytes": "BytesKind"}


def pr_kind(f):
    if f.cat == "scalar":
        return PR_KIND[f.kind]
    return "EnumKind" if f.cat == "enum" else "MessageKind"


def cycle(S, n):
    """A shortest path of message fields from n back to n, or None: per step the Go field (a
    oneof member: its holder), the number, and the wrapper type (alias.W, or None)."""
    q = deque([(n, [])])
    seen = set()
    while q:
        t, path = q.popleft()
        for f in S.m[t]:
            if f.cat != "message":
                continue
            p2 = path + [(f.holder if f.oneof is not None else f.name, f.num, f.wrapper)]
            if f.kind == n:
                return p2
            if f.kind not in seen:
                seen.add(f.kind)
                q.append((f.kind, p2))
    return None


def unknown_num(S):
    """A field number no message has."""
    used = {f.num for fs in S.m.values() for f in fs}
    k = 1
    while k in used:
        k += 1
    return k


TEST_HELPERS = r'''
// pbType: a message type of the codec, with its fields as the generator derived them.
type pbType struct {
	name   string
	new    func() proto.Message
	fields []pbField
	// nest: the Go field names and numbers of a path of message fields from the type back to
	// itself (nil: not recursive); nestWrap: per step, the oneof wrapper type (*W) or nil
	nest     []string
	nestNums []protowire.Number
	nestWrap []reflect.Type
	// req: the type has a required field; init: it reaches one (Marshal and Unmarshal check
	// them)
	req, init bool
}

type pbField struct {
	goName string
	num    protowire.Number
	kind   protoreflect.Kind
	rep    bool
	packed bool
	ref    string // a message or enum field's type's full name
	goType reflect.Type
	pres   bool         // explicit presence (not a message, not in a oneof)
	req    bool         // required
	utf8   bool         // a string field whose UTF-8 is checked
	oneof  string       // the (non-synthetic) oneof's name
	holder string       // a oneof member's holder field
	wrap   reflect.Type // a oneof member's wrapper type (*W); goName is W's field
}

func pbFullName(m proto.Message) string {
	return string(m.ProtoReflect().Descriptor().FullName())
}

func pbTypeOf[T any]() reflect.Type {
	return reflect.TypeOf((*T)(nil)).Elem()
}

// pbHolderType: the type of T's struct field name (a oneof's holder).
func pbHolderType[T any](name string) reflect.Type {
	f, ok := reflect.TypeOf((*T)(nil)).Elem().FieldByName(name)
	if !ok {
		panic("no field " + name)
	}
	return f.Type
}

func pbNil(m proto.Message) proto.Message {
	return reflect.Zero(reflect.TypeOf(m)).Interface().(proto.Message)
}

// pbTagNumber: the field number in a protobuf struct tag ("varint,4,opt,name=op,...").
func pbTagNumber(tag string) protowire.Number {
	parts := strings.Split(tag, ",")
	if len(parts) < 2 {
		return -1
	}
	n, err := strconv.Atoi(parts[1])
	if err != nil {
		return -1
	}
	return protowire.Number(n)
}

// TestProtoShapes: each codec message's fields are exactly the message's (its descriptor and
// its Go struct), and the message is in the codec's subset.
func TestProtoShapes(t *testing.T) {
	for _, tp := range pbTypes() {
		m := tp.new()
		md := m.ProtoReflect().Descriptor()
		if pbFullName(m) == "" {
			t.Errorf("%s: no descriptor", tp.name)
			continue
		}
		if sx := md.ParentFile().Syntax(); sx != protoreflect.Proto3 && sx != protoreflect.Proto2 {
			t.Errorf("%s: syntax %v, not proto2 or proto3 (outside the codec)", tp.name, sx)
		}
		if md.ExtensionRanges().Len() != 0 {
			t.Errorf("%s: has extension ranges (outside the codec)", tp.name)
		}
		if md.Fields().Len() != len(tp.fields) {
			t.Errorf("%s: the message has %d fields, the generator derived %d", tp.name, md.Fields().Len(), len(tp.fields))
		}
		st := reflect.TypeOf(m).Elem()
		exported := 0
		for i := 0; i < st.NumField(); i++ {
			if st.Field(i).IsExported() {
				exported++
			}
		}
		holders := map[string]bool{}
		plain := 0
		for _, f := range tp.fields {
			if f.oneof != "" {
				holders[f.holder] = true
			} else {
				plain++
			}
		}
		if exported != plain+len(holders) {
			t.Errorf("%s: the Go struct has %d exported fields, the generator derived %d fields and %d oneofs",
				tp.name, exported, plain, len(holders))
		}
		req := false
		for i := 0; i < md.Fields().Len(); i++ {
			req = req || md.Fields().Get(i).Cardinality() == protoreflect.Required
		}
		if req != tp.req {
			t.Errorf("%s: required fields %v, the generator says %v", tp.name, req, tp.req)
		}
		for _, f := range tp.fields {
			fd := md.Fields().ByNumber(f.num)
			if fd == nil {
				t.Errorf("%s.%s: the message has no field %d", tp.name, f.goName, f.num)
				continue
			}
			if fd.Kind() != f.kind || fd.IsList() != f.rep || fd.IsMap() || fd.IsPacked() != f.packed {
				t.Errorf("%s.%s (%d): kind %v, list %v, map %v, packed %v; the generator says %v, %v, false, %v",
					tp.name, f.goName, f.num, fd.Kind(), fd.IsList(), fd.IsMap(), fd.IsPacked(), f.kind, f.rep, f.packed)
			}
			od := fd.ContainingOneof()
			if od != nil && od.IsSynthetic() {
				od = nil
			}
			oneof := ""
			if od != nil {
				oneof = string(od.Name())
			}
			pres := fd.HasPresence() && f.kind != protoreflect.MessageKind && od == nil
			if oneof != f.oneof || pres != f.pres || (fd.Cardinality() == protoreflect.Required) != f.req {
				t.Errorf("%s.%s: oneof %q, presence %v, required %v; the generator says %q, %v, %v", tp.name,
					f.goName, oneof, pres, fd.Cardinality() == protoreflect.Required, f.oneof, f.pres, f.req)
			}
			if fd.Kind() == protoreflect.StringKind && f.utf8 != (fd.Syntax() == protoreflect.Proto3) {
				t.Errorf("%s.%s: a %v string, the generator says UTF-8 checked %v", tp.name, f.goName, fd.Syntax(), f.utf8)
			}
			ref := ""
			if fd.Message() != nil {
				ref = string(fd.Message().FullName())
			} else if fd.Enum() != nil {
				ref = string(fd.Enum().FullName())
			}
			if ref != f.ref {
				t.Errorf("%s.%s: type %q, the generator says %q", tp.name, f.goName, ref, f.ref)
			}
			ft := st
			if f.oneof != "" {
				hf, ok := st.FieldByName(f.holder)
				if !ok || hf.Tag.Get("protobuf_oneof") != f.oneof || hf.Type.Kind() != reflect.Interface ||
					!f.wrap.Implements(hf.Type) {
					t.Errorf("%s.%s: holder %s (%v, tag %q) of oneof %s, wrapper %v", tp.name, f.goName, f.holder,
						hf.Type, hf.Tag.Get("protobuf_oneof"), f.oneof, f.wrap)
					continue
				}
				ft = f.wrap.Elem()
			}
			sf, ok := ft.FieldByName(f.goName)
			if !ok || sf.Type != f.goType || pbTagNumber(sf.Tag.Get("protobuf")) != f.num {
				t.Errorf("%s.%s: Go field %v (tag %q), the generator says %v number %d", tp.name, f.goName,
					sf.Type, sf.Tag.Get("protobuf"), f.goType, f.num)
			}
		}
	}
}

// pbScaled: n scaled by the environment variable PBGEN_TEST_SCALE (a float; default 1), at
// least 1.
func pbScaled(n int) int {
	f, err := strconv.ParseFloat(os.Getenv("PBGEN_TEST_SCALE"), 64)
	if err != nil || f <= 0 {
		return n
	}
	if k := int(float64(n) * f); k > 0 {
		return k
	}
	return 1
}

// pbRndInt: an integer, often an edge value.
func pbRndInt(r *rand.Rand) int64 {
	switch r.Intn(10) {
	case 0:
		return 0
	case 1:
		return -1
	case 2:
		return 1
	case 3:
		return math.MinInt64
	case 4:
		return math.MaxInt64
	case 5:
		return int64(r.Intn(300)) - 150
	case 6:
		return []int64{math.MinInt32, math.MaxInt32, math.MaxUint32, 1 << 31, 1 << 32, 127, 128}[r.Intn(7)]
	}
	return int64(r.Uint64() >> uint(r.Intn(64)))
}

var pbPieces = []string{"a", "xyz", " ", "0", "é", "日本", "\U0001F600", "\x00", "\x7f", "￿"}
var pbBadPieces = []string{"\xff", "\xed\xa0\x80", "\xc0\x80", "\xe2\x82", "\xf4\x90\x80\x80", "\x80"}

// pbRndString: a string of valid UTF-8 pieces, rarely with an invalid one.
func pbRndString(r *rand.Rand) string {
	var sb strings.Builder
	for k := r.Intn(5); k > 0; k-- {
		if r.Intn(60) == 0 {
			sb.WriteString(pbBadPieces[r.Intn(len(pbBadPieces))])
		} else {
			sb.WriteString(pbPieces[r.Intn(len(pbPieces))])
		}
	}
	return sb.String()
}

// pbRandFill sets random values in the exported fields of a message struct v (some left zero).
func pbRandFill(r *rand.Rand, v reflect.Value, depth int) {
	for i := 0; i < v.NumField(); i++ {
		if !v.Type().Field(i).IsExported() || r.Intn(3) == 0 {
			continue
		}
		pbRandValue(r, v.Field(i), depth)
	}
}

func pbRandValue(r *rand.Rand, f reflect.Value, depth int) {
	switch f.Kind() {
	case reflect.Int32, reflect.Int64:
		f.SetInt(pbRndInt(r))
	case reflect.Uint32, reflect.Uint64:
		f.SetUint(uint64(pbRndInt(r)))
	case reflect.Bool:
		f.SetBool(r.Intn(2) == 0)
	case reflect.String:
		f.SetString(pbRndString(r))
	case reflect.Pointer:
		if f.Type().Elem().Kind() != reflect.Struct { // explicit presence: often a zero value
			p := reflect.New(f.Type().Elem())
			if r.Intn(3) != 0 {
				pbRandValue(r, p.Elem(), depth)
			}
			f.Set(p)
			return
		}
		if depth >= 5 {
			return
		}
		p := reflect.New(f.Type().Elem())
		if r.Intn(4) != 0 {
			pbRandFill(r, p.Elem(), depth+1)
		}
		f.Set(p)
	case reflect.Interface: // a oneof: one of its wrappers (rarely a typed nil one)
		ws := pbOneofWrappers[f.Type()]
		if len(ws) == 0 {
			panic("pbRandValue: no wrappers for " + f.Type().String())
		}
		w := ws[r.Intn(len(ws))]
		if r.Intn(10) == 0 {
			f.Set(reflect.Zero(w))
			return
		}
		p := reflect.New(w.Elem())
		if r.Intn(5) != 0 {
			pbRandValue(r, p.Elem().Field(0), depth)
		}
		f.Set(p)
	case reflect.Slice:
		if f.Type().Elem().Kind() == reflect.Uint8 {
			switch r.Intn(4) {
			case 0:
				return
			case 1:
				f.SetBytes([]byte{})
			default:
				b := make([]byte, r.Intn(20))
				r.Read(b)
				f.SetBytes(b)
			}
			return
		}
		switch r.Intn(6) {
		case 0:
			return
		case 1:
			f.Set(reflect.MakeSlice(f.Type(), 0, r.Intn(2)))
			return
		}
		n := 1 + r.Intn(4)
		s := reflect.MakeSlice(f.Type(), n, n)
		for i := 0; i < n; i++ {
			if s.Index(i).Kind() == reflect.Pointer && r.Intn(8) == 0 {
				continue // a nil element
			}
			pbRandValue(r, s.Index(i), depth+1)
		}
		f.Set(s)
	default:
		panic("pbRandValue: kind " + f.Kind().String())
	}
}

// pbChain: a message of type tp nested d deep along tp.nest.
func pbChain(tp pbType, d int) proto.Message {
	m := tp.new()
	cur := reflect.ValueOf(m).Elem()
	for i := 0; i < d; i++ {
		f := cur.FieldByName(tp.nest[i%len(tp.nest)])
		var child reflect.Value
		if w := tp.nestWrap[i%len(tp.nest)]; w != nil {
			wv := reflect.New(w.Elem())
			child = reflect.New(wv.Elem().Field(0).Type().Elem())
			wv.Elem().Field(0).Set(child)
			f.Set(wv)
		} else if f.Kind() == reflect.Pointer {
			child = reflect.New(f.Type().Elem())
			f.Set(child)
		} else {
			child = reflect.New(f.Type().Elem().Elem())
			f.Set(reflect.Append(f, child))
		}
		cur = child.Elem()
	}
	return m
}

// pbUnknownEq: a and b (messages of one type) have the same unknown fields, at every level
// (proto.Equal compares them as bytes, but not nil-ness or what pbEq checks; pbEq skips them).
func pbUnknownEq(a, b proto.Message) bool {
	return pbUnknownWalk(reflect.ValueOf(a), reflect.ValueOf(b))
}

func pbUnknownWalk(a, b reflect.Value) bool {
	switch a.Kind() {
	case reflect.Pointer:
		if a.IsNil() || b.IsNil() {
			return a.IsNil() == b.IsNil()
		}
		if am, ok := a.Interface().(proto.Message); ok {
			if !bytes.Equal(am.ProtoReflect().GetUnknown(), b.Interface().(proto.Message).ProtoReflect().GetUnknown()) {
				return false
			}
		}
		return pbUnknownWalk(a.Elem(), b.Elem())
	case reflect.Interface:
		if a.IsNil() || b.IsNil() {
			return a.IsNil() == b.IsNil()
		}
		return a.Elem().Type() == b.Elem().Type() && pbUnknownWalk(a.Elem(), b.Elem())
	case reflect.Struct:
		for i := 0; i < a.NumField(); i++ {
			if a.Type().Field(i).IsExported() && !pbUnknownWalk(a.Field(i), b.Field(i)) {
				return false
			}
		}
	case reflect.Slice:
		if a.Type().Elem().Kind() == reflect.Uint8 || a.Len() != b.Len() {
			return a.Len() == b.Len()
		}
		for i := 0; i < a.Len(); i++ {
			if !pbUnknownWalk(a.Index(i), b.Index(i)) {
				return false
			}
		}
	}
	return true
}

// pbEq: a and b are equal in their exported fields, strictly (nil and empty slices differ).
func pbEq(a, b reflect.Value) bool {
	switch a.Kind() {
	case reflect.Pointer:
		if a.IsNil() || b.IsNil() {
			return a.IsNil() == b.IsNil()
		}
		return pbEq(a.Elem(), b.Elem())
	case reflect.Interface:
		if a.IsNil() || b.IsNil() {
			return a.IsNil() == b.IsNil()
		}
		return a.Elem().Type() == b.Elem().Type() && pbEq(a.Elem(), b.Elem())
	case reflect.Struct:
		for i := 0; i < a.NumField(); i++ {
			if a.Type().Field(i).IsExported() && !pbEq(a.Field(i), b.Field(i)) {
				return false
			}
		}
		return true
	case reflect.Slice:
		if a.IsNil() != b.IsNil() || a.Len() != b.Len() {
			return false
		}
		for i := 0; i < a.Len(); i++ {
			if !pbEq(a.Index(i), b.Index(i)) {
				return false
			}
		}
		return true
	}
	return a.Interface() == b.Interface()
}

var pbStats struct {
	marshalErrs, marshalOK int
}

// pbErrClass: the class of an error, from its text (the codec models no more than this): the
// real messages (internal/impl's errInvalidUTF8, internal/errors' RequiredNotSet and
// MismatchedSizeCalculation) and the codec's (pbcodec.Error's Msg) share these words.
func pbErrClass(err error) string {
	switch {
	case err == nil:
		return "nil"
	case strings.Contains(err.Error(), "invalid UTF-8"):
		return "utf8"
	case strings.Contains(err.Error(), "required field"):
		return "required"
	case strings.Contains(err.Error(), "size mismatch"):
		return "mismatch"
	}
	return "other"
}

// pbCheckMarshal: the codec's Marshal is real proto.Marshal: bytes, nil-or-not, error-or-not (with
// pbExact, the same-package methods: also the error's class, and the bytes that come with it).
func pbCheckMarshal(t *testing.T, m proto.Message) {
	t.Helper()
	want, werr := proto.Marshal(m)
	got, gerr := pbMarshal(m)
	if (werr != nil) != (gerr != nil) || ((werr == nil || pbExact) && (!bytes.Equal(got, want) || (got == nil) != (want == nil))) ||
		(pbExact && pbErrClass(werr) != pbErrClass(gerr)) {
		t.Fatalf("Marshal(%v):\n real  %x (nil %v) %v\n codec %x (nil %v) %v", m, want, want == nil, werr, got, got == nil, gerr)
	}
	if werr != nil {
		pbStats.marshalErrs++
	} else {
		pbStats.marshalOK++
	}
}

// TestProtoMarshal: random values of every type of the codec (edge integers, nil and empty slices,
// nil elements, nested nils, non-ASCII and invalid UTF-8), nil and empty messages, and deep
// nesting.
func TestProtoMarshal(t *testing.T) {
	r := rand.New(rand.NewSource(1))
	for _, tp := range pbTypes() {
		pbCheckMarshal(t, pbNil(tp.new()))
		pbCheckMarshal(t, tp.new())
		for it := 0; it < pbScaled(3000); it++ {
			m := tp.new()
			pbRandFill(r, reflect.ValueOf(m).Elem(), 0)
			pbCheckMarshal(t, m)
		}
		if tp.nest != nil {
			for _, d := range []int{1, 2, 100, 10001, 10003} {
				pbCheckMarshal(t, pbChain(tp, d))
			}
		}
	}
	if (pbHasStrings || pbHasRequired) && pbStats.marshalErrs == 0 {
		t.Fatalf("no Marshal error (invalid UTF-8, a required field not set) seen")
	}
	t.Logf("%d encodings, %d errors", pbStats.marshalOK, pbStats.marshalErrs)
}

// pbSamples: real encodings of random values of every type of the codec (a third of those of
// types with required fields marshaled with AllowPartial: missing some).
func pbSamples(r *rand.Rand, n int) [][]byte {
	types := pbTypes()
	var out [][]byte
	for len(out) < n {
		tp := types[r.Intn(len(types))]
		m := tp.new()
		pbRandFill(r, reflect.ValueOf(m).Elem(), 0)
		b, err := proto.Marshal(m)
		if err != nil && tp.init && r.Intn(3) == 0 {
			b, err = proto.MarshalOptions{AllowPartial: true}.Marshal(m)
		}
		if err == nil {
			out = append(out, b)
		}
	}
	return out
}

// pbCheckUnmarshal decodes data into a fresh and a pre-filled message of type tp, by real
// proto.Unmarshal and by the codec: error-or-not, and on success equal values (pbEq: exported
// fields, nil-or-not; proto.Equal to the real one's without unknown fields). It returns
// whether the real one succeeded.
func pbCheckUnmarshal(t *testing.T, r *rand.Rand, tp pbType, data []byte) bool {
	t.Helper()
	var werr error
	for _, fill := range []bool{false, true} {
		a, b := tp.new(), tp.new()
		if fill {
			s := r.Int63()
			pbRandFill(rand.New(rand.NewSource(s)), reflect.ValueOf(a).Elem(), 0)
			pbRandFill(rand.New(rand.NewSource(s)), reflect.ValueOf(b).Elem(), 0)
		}
		werr = proto.Unmarshal(data, a)
		gerr := pbUnmarshal(data, b)
		if (werr != nil) != (gerr != nil) || (pbExact && (pbErrClass(werr) == "required") != (pbErrClass(gerr) == "required")) {
			t.Fatalf("Unmarshal(%x) into %s (pre-filled %v): real %v, codec %v", data, tp.name, fill, werr, gerr)
		}
		if werr != nil && !pbExact {
			continue
		}
		// (with pbExact: what an error leaves in the message too, and the unknown fields)
		if !pbEq(reflect.ValueOf(a), reflect.ValueOf(b)) || (pbExact && !pbUnknownEq(a, b)) {
			t.Fatalf("Unmarshal(%x) into %s (pre-filled %v, error %v):\n real  %v\n codec %v", data, tp.name, fill, werr, a, b)
		}
		if werr != nil {
			continue
		}
		d := tp.new() // the real one's value, without unknown fields (with pbExact: with them)
		if err := (proto.UnmarshalOptions{DiscardUnknown: !pbExact}).Unmarshal(data, d); err != nil || !proto.Equal(d, b) {
			t.Fatalf("Unmarshal(%x) into %s: not proto.Equal:\n real  %v\n codec %v", data, tp.name, a, b)
		}
	}
	return werr == nil
}

// pbCheckUnmarshalFresh is pbCheckUnmarshal for a fresh target only (for large inputs).
func pbCheckUnmarshalFresh(t *testing.T, tp pbType, data []byte) bool {
	t.Helper()
	a, b := tp.new(), tp.new()
	werr := proto.Unmarshal(data, a)
	gerr := pbUnmarshal(data, b)
	if (werr != nil) != (gerr != nil) {
		t.Fatalf("Unmarshal(len %d) into %s: real %v, codec %v", len(data), tp.name, werr, gerr)
	}
	if (werr == nil || pbExact) && (!pbEq(reflect.ValueOf(a), reflect.ValueOf(b)) || (pbExact && !pbUnknownEq(a, b))) {
		t.Fatalf("Unmarshal(len %d) into %s: values differ", len(data), tp.name)
	}
	return werr == nil
}

// TestProtoUnmarshal: real encodings of every type of the codec, decoded into every type of the codec.
func TestProtoUnmarshal(t *testing.T) {
	r := rand.New(rand.NewSource(2))
	types := pbTypes()
	samples := pbSamples(r, 500)
	for _, s := range samples {
		for _, tp := range types {
			pbCheckUnmarshal(t, r, tp, s)
		}
	}
}

// pbRaw: a field of an encoding, as protowire splits it.
type pbRaw struct {
	tag []byte
	num protowire.Number
	typ protowire.Type
	val []byte
}

// pbSplit splits b into its fields, and the rest that does not parse.
func pbSplit(b []byte) ([]pbRaw, []byte) {
	var fs []pbRaw
	for len(b) > 0 {
		num, typ, n := protowire.ConsumeTag(b)
		if n < 0 {
			break
		}
		m := protowire.ConsumeFieldValue(num, typ, b[n:])
		if m < 0 {
			break
		}
		fs = append(fs, pbRaw{b[:n], num, typ, b[n : n+m]})
		b = b[n+m:]
	}
	return fs, b
}

func pbJoin(fs []pbRaw, rest []byte) []byte {
	var out []byte
	for _, f := range fs {
		out = append(out, f.tag...)
		out = append(out, f.val...)
	}
	return append(out, rest...)
}

// pbOverlong: v as a varint of exactly n bytes (n >= its size; n > 10 is malformed).
func pbOverlong(v uint64, n int) []byte {
	b := protowire.AppendVarint(nil, v)
	for len(b) < n {
		b[len(b)-1] |= 0x80
		b = append(b, 0)
	}
	return b
}

// pbRndVarint: a varint value, often an edge one.
func pbRndVarint(r *rand.Rand) uint64 {
	return uint64(pbRndInt(r))
}

// pbRndField: a random field of number num and wire type typ (any of 0..7; 6 and 7 are
// reserved), with a value of that type (a group: random fields inside, nested, ended by its
// own number, or rarely another).
func pbRndField(r *rand.Rand, num protowire.Number, typ protowire.Type, samples [][]byte, depth int) []byte {
	b := protowire.AppendTag(nil, num, typ)
	switch typ {
	case protowire.VarintType:
		return protowire.AppendVarint(b, pbRndVarint(r))
	case protowire.Fixed32Type:
		return protowire.AppendFixed32(b, r.Uint32())
	case protowire.Fixed64Type:
		return protowire.AppendFixed64(b, r.Uint64())
	case protowire.BytesType:
		switch r.Intn(4) {
		case 0:
			return protowire.AppendBytes(b, samples[r.Intn(len(samples))])
		case 1:
			return protowire.AppendString(b, pbRndString(r))
		case 2:
			var p []byte
			for k := r.Intn(4); k > 0; k-- {
				p = protowire.AppendVarint(p, pbRndVarint(r))
			}
			return protowire.AppendBytes(b, p)
		}
		p := make([]byte, r.Intn(9))
		r.Read(p)
		return protowire.AppendBytes(b, p)
	case protowire.StartGroupType:
		for k := r.Intn(4); k > 0; k-- {
			t2 := protowire.Type(r.Intn(6))
			if t2 == protowire.EndGroupType || (t2 == protowire.StartGroupType && depth > 2) {
				t2 = protowire.VarintType
			}
			n2 := protowire.Number(1 + r.Intn(20))
			if r.Intn(10) == 0 {
				n2 = protowire.Number(1<<31 - 1) // above MaxValidNumber: protowire skips it in a group
			}
			b = append(b, pbRndField(r, n2, t2, samples, depth+1)...)
		}
		end := num
		if r.Intn(10) == 0 {
			end = num + 1
		}
		return protowire.AppendTag(b, end, protowire.EndGroupType)
	}
	return b
}

func pbRndNum(r *rand.Rand) protowire.Number {
	if r.Intn(3) == 0 {
		return protowire.Number(1 + r.Intn(20))
	}
	return pbNums[r.Intn(len(pbNums))]
}

// pbMutate: a mutation of an encoding.
func pbMutate(r *rand.Rand, b []byte, samples [][]byte, depth int) []byte {
	fs, rest := pbSplit(b)
	insert := func(i int, f []byte) []byte {
		pos := 0
		if len(fs) > 0 {
			pos = len(pbJoin(fs[:i], nil))
		}
		return append(append(append([]byte{}, b[:pos]...), f...), b[pos:]...)
	}
	k := r.Intn(17)
	if len(fs) == 0 && k >= 3 && k <= 11 {
		k = 2
	}
	var i int
	if len(fs) > 0 {
		i = r.Intn(len(fs))
	}
	switch k {
	case 0: // cut short
		return b[:r.Intn(len(b)+1)]
	case 1: // a byte changed
		if len(b) == 0 {
			return []byte{byte(r.Intn(256))}
		}
		c := append([]byte{}, b...)
		c[r.Intn(len(c))] = []byte{0, 0x7f, 0x80, 0xff, 0x08, 0x0b, 0x0c, 0x0e, 0x0f, byte(r.Intn(256))}[r.Intn(10)]
		return c
	case 2: // an unknown or known field of any wire type inserted
		return insert(r.Intn(len(fs)+1), pbRndField(r, pbRndNum(r), protowire.Type(r.Intn(8)), samples, 0))
	case 3: // a field repeated
		return insert(r.Intn(len(fs)+1), pbJoin(fs[i:i+1], nil))
	case 4: // two fields swapped
		j := r.Intn(len(fs))
		fs[i], fs[j] = fs[j], fs[i]
		return pbJoin(fs, rest)
	case 5: // a length-delimited field read as packed varints, written unpacked
		if fs[i].typ != protowire.BytesType {
			return b
		}
		p, _ := protowire.ConsumeBytes(fs[i].val)
		var out []byte
		for len(p) > 0 {
			v, n := protowire.ConsumeVarint(p)
			if n < 0 {
				return b
			}
			out = protowire.AppendVarint(protowire.AppendTag(out, fs[i].num, protowire.VarintType), v)
			p = p[n:]
		}
		fs[i] = pbRaw{nil, fs[i].num, protowire.VarintType, out}
		return pbJoin(fs, rest)
	case 6: // a varint field (and the next ones of its number) written packed
		if fs[i].typ != protowire.VarintType {
			return b
		}
		var p []byte
		j := i
		for j < len(fs) && fs[j].num == fs[i].num && fs[j].typ == protowire.VarintType {
			p = append(p, fs[j].val...)
			j++
		}
		nf := pbRaw{protowire.AppendTag(nil, fs[i].num, protowire.BytesType), fs[i].num, protowire.BytesType, protowire.AppendBytes(nil, p)}
		return pbJoin(append(append(append([]pbRaw{}, fs[:i]...), nf), fs[j:]...), rest)
	case 7: // an overlong tag or varint value (up to 11 bytes: malformed)
		n := 1 + r.Intn(11)
		if r.Intn(2) == 0 || fs[i].typ != protowire.VarintType {
			v, _ := protowire.ConsumeVarint(fs[i].tag)
			if m := protowire.SizeVarint(v); n < m {
				n = m
			}
			fs[i].tag = pbOverlong(v, n)
		} else {
			v, _ := protowire.ConsumeVarint(fs[i].val)
			if m := protowire.SizeVarint(v); n < m {
				n = m
			}
			fs[i].val = pbOverlong(v, n)
		}
		return pbJoin(fs, rest)
	case 8: // a field number 0, at or past the largest, or past protowire's
		nums := []uint64{0, 1<<29 - 1, 1 << 29, 1<<31 - 1, 1 << 31, 1 << 32, 1 << 60}
		fs[i].tag = protowire.AppendVarint(nil, nums[r.Intn(len(nums))]<<3|uint64(fs[i].typ))
		return pbJoin(fs, rest)
	case 9: // another wire type (the value kept, or a value of the new type)
		typ := protowire.Type(r.Intn(8))
		if r.Intn(2) == 0 {
			fs[i].tag = protowire.AppendTag(nil, fs[i].num, typ)
			return pbJoin(fs, rest)
		}
		f := pbRndField(r, fs[i].num, typ, samples, 0)
		fs[i] = pbRaw{nil, fs[i].num, typ, f}
		return pbJoin(fs, rest)
	case 10: // a nested encoding mutated
		if fs[i].typ != protowire.BytesType || depth > 3 {
			return b
		}
		p, _ := protowire.ConsumeBytes(fs[i].val)
		fs[i].val = protowire.AppendBytes(nil, pbMutate(r, append([]byte{}, p...), samples, depth+1))
		return pbJoin(fs, rest)
	case 11: // invalid UTF-8 in a length-delimited field
		if fs[i].typ != protowire.BytesType {
			return b
		}
		p, _ := protowire.ConsumeBytes(fs[i].val)
		q := append([]byte{}, p...)
		bad := pbBadPieces[r.Intn(len(pbBadPieces))]
		at := r.Intn(len(q) + 1)
		q = append(q[:at], append([]byte(bad), q[at:]...)...)
		fs[i].val = protowire.AppendBytes(nil, q)
		return pbJoin(fs, rest)
	case 12: // a stray end-group, start-group or reserved tag
		typ := []protowire.Type{protowire.EndGroupType, protowire.StartGroupType, 6, 7}[r.Intn(4)]
		return insert(r.Intn(len(fs)+1), protowire.AppendTag(nil, pbRndNum(r), typ))
	case 13: // random bytes appended
		c := make([]byte, 1+r.Intn(4))
		r.Read(c)
		return append(append([]byte{}, b...), c...)
	case 14: // another encoding appended (merged)
		return append(append([]byte{}, b...), samples[r.Intn(len(samples))]...)
	case 15: // a field dropped
		if len(fs) == 0 {
			return b
		}
		return pbJoin(append(append([]pbRaw{}, fs[:i]...), fs[i+1:]...), rest)
	}
	// a length-delimited field replaced by another encoding (another message type)
	if len(fs) == 0 || fs[i].typ != protowire.BytesType {
		return b
	}
	fs[i].val = protowire.AppendBytes(nil, samples[r.Intn(len(samples))])
	return pbJoin(fs, rest)
}

// TestProtoMutations: mutated encodings decoded into every type of the codec.
func TestProtoMutations(t *testing.T) {
	r := rand.New(rand.NewSource(3))
	types := pbTypes()
	samples := pbSamples(r, 300)
	nOK, nErr := 0, 0
	iters := pbScaled(40000)
	for it := 0; it < iters; it++ {
		data := samples[r.Intn(len(samples))]
		for m := 1 + r.Intn(3); m > 0; m-- {
			data = pbMutate(r, data, samples, 0)
		}
		if pbCheckUnmarshal(t, r, types[r.Intn(len(types))], data) {
			nOK++
		} else {
			nErr++
		}
	}
	t.Logf("%d decoded, %d errors", nOK, nErr)
	if nOK < iters/10 || nErr < iters/10 {
		t.Fatalf("too few of one outcome: %d decoded, %d errors", nOK, nErr)
	}
}

// pbPayloads: values of each wire type (after a tag), edge ones and malformed ones.
func pbPayloads(samples [][]byte) map[protowire.Type][][]byte {
	v := func(x uint64) []byte { return protowire.AppendVarint(nil, x) }
	out := map[protowire.Type][][]byte{}
	for _, x := range []uint64{0, 1, 2, 127, 128, 300, 1<<31 - 1, 1 << 31, 1<<32 - 1, 1 << 32, 1<<32 + 5,
		1<<63 - 1, 1 << 63, 1<<64 - 1} {
		out[protowire.VarintType] = append(out[protowire.VarintType], v(x))
	}
	out[protowire.VarintType] = append(out[protowire.VarintType], pbOverlong(0, 10), pbOverlong(1, 10),
		pbOverlong(1, 11), []byte{0x80}, []byte{0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x02}, nil)
	for _, x := range []uint32{0, 1, 1<<31 - 1, 1 << 31, 1<<32 - 1} {
		out[protowire.Fixed32Type] = append(out[protowire.Fixed32Type], protowire.AppendFixed32(nil, x))
	}
	out[protowire.Fixed32Type] = append(out[protowire.Fixed32Type], []byte{1, 2, 3})
	for _, x := range []uint64{0, 1, 1<<63 - 1, 1 << 63, 1<<64 - 1} {
		out[protowire.Fixed64Type] = append(out[protowire.Fixed64Type], protowire.AppendFixed64(nil, x))
	}
	out[protowire.Fixed64Type] = append(out[protowire.Fixed64Type], []byte{1, 2, 3, 4, 5, 6, 7})
	packed := append(append(v(1), v(300)...), v(1<<63)...)
	for _, b := range [][]byte{{}, []byte("a"), []byte("\xff"), []byte("\u00e9"), []byte("\xed\xa0\x80"),
		packed, {0x80}, {1, 2, 3, 4}, {1, 2, 3, 4, 5}, {1, 2, 3, 4, 5, 6, 7, 8}, {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
		protowire.AppendBytes(protowire.AppendTag(nil, 1, protowire.BytesType), nil)} {
		out[protowire.BytesType] = append(out[protowire.BytesType], protowire.AppendBytes(nil, b))
	}
	for _, s := range samples[:8] {
		out[protowire.BytesType] = append(out[protowire.BytesType], protowire.AppendBytes(nil, s))
	}
	out[protowire.BytesType] = append(out[protowire.BytesType], []byte{5, 1}, []byte{0x80})
	return out
}

// TestProtoFields: every listed field number (and an unknown one) of every type of the codec, with
// values of every wire type (edge and malformed ones), once and twice (merging), into fresh and
// pre-filled targets.
func TestProtoFields(t *testing.T) {
	r := rand.New(rand.NewSource(5))
	pl := pbPayloads(pbSamples(r, 8))
	for _, tp := range pbTypes() {
		nums := []protowire.Number{pbUnknownNum}
		for _, f := range tp.fields {
			nums = append(nums, f.num)
		}
		for _, num := range nums {
			var fields [][]byte
			for typ := protowire.Type(0); typ < 8; typ++ {
				tag := protowire.AppendTag(nil, num, typ)
				switch typ {
				case protowire.StartGroupType:
					end := protowire.AppendTag(nil, num, protowire.EndGroupType)
					inner := protowire.AppendVarint(protowire.AppendTag(nil, 1, protowire.VarintType), 1)
					fields = append(fields, append(append([]byte{}, tag...), end...),
						append(append(append([]byte{}, tag...), inner...), end...), tag,
						append(append([]byte{}, tag...), protowire.AppendTag(nil, num+1, protowire.EndGroupType)...))
				case protowire.EndGroupType, 6, 7:
					fields = append(fields, tag)
				default:
					for _, p := range pl[typ] {
						fields = append(fields, append(append([]byte{}, tag...), p...))
					}
				}
			}
			for _, a := range fields {
				pbCheckUnmarshal(t, r, tp, a)
			}
			for k := 0; k < 80; k++ {
				a, b := fields[r.Intn(len(fields))], fields[r.Intn(len(fields))]
				pbCheckUnmarshal(t, r, tp, append(append([]byte{}, a...), b...))
			}
		}
		// a message field twice or three times, with encodings of its own type (merged)
		for _, f := range tp.fields {
			if f.kind != protoreflect.MessageKind {
				continue
			}
			newf := pbAllNew[f.ref]
			for k := 0; k < 40; k++ {
				var data []byte
				for j := 2 + r.Intn(2); j > 0; j-- {
					m := newf()
					pbRandFill(r, reflect.ValueOf(m).Elem(), 0)
					e, err := proto.Marshal(m)
					if err != nil {
						continue
					}
					data = protowire.AppendBytes(protowire.AppendTag(data, f.num, protowire.BytesType), e)
				}
				pbCheckUnmarshal(t, r, tp, data)
			}
		}
	}
}

// pbGroup: an unknown group field num with d groups nested (d >= 1), each with a field.
func pbGroup(num protowire.Number, d int) []byte {
	var b []byte
	for i := 0; i < d; i++ {
		b = protowire.AppendTag(b, num, protowire.StartGroupType)
	}
	b = protowire.AppendVarint(protowire.AppendTag(b, num, protowire.VarintType), 5)
	for i := 0; i < d; i++ {
		b = protowire.AppendTag(b, num, protowire.EndGroupType)
	}
	return b
}

// pbNest: messages nested k deep along the field numbers nums (cyclically), with inner in the
// innermost.
func pbNest(nums []protowire.Number, k int, inner []byte) []byte {
	b := inner
	for i := k - 1; i >= 0; i-- {
		c := protowire.AppendTag(make([]byte, 0, len(b)+16), nums[i%len(nums)], protowire.BytesType)
		b = protowire.AppendBytes(c, b)
	}
	return b
}

// TestProtoDepth: messages nested at and past the recursion limit (10000 messages, the
// outermost included), and unknown groups nested at and past protowire's (inside the outermost
// message, and inside a deeply nested one).
func TestProtoDepth(t *testing.T) {
	r := rand.New(rand.NewSource(4))
	for _, tp := range pbTypes() {
		// (the expected outcomes below hold for messages that need no required field; the
		// codec is compared with the real one in every case)
		for _, d := range []int{1, 2, 10001, 10002} {
			ok := pbCheckUnmarshal(t, r, tp, pbGroup(pbUnknownNum, d))
			if ok != (d <= 10001) && !tp.req {
				t.Fatalf("%s: a group nested %d deep: real %v", tp.name, d, ok)
			}
		}
		if tp.nest == nil {
			continue
		}
		for _, k := range []int{1, 2, 9999, 10000, 10001} {
			ok := pbCheckUnmarshalFresh(t, tp, pbNest(tp.nestNums, k, nil))
			if ok != (k < 10000) && !tp.init {
				t.Fatalf("%s: nested %d deep: real %v", tp.name, k, ok)
			}
		}
		// groups at protowire's limit inside messages at the recursion limit
		ok1 := pbCheckUnmarshalFresh(t, tp, pbNest(tp.nestNums, 9999, pbGroup(pbUnknownNum, 10001)))
		ok2 := pbCheckUnmarshalFresh(t, tp, pbNest(tp.nestNums, 9999, pbGroup(pbUnknownNum, 10002)))
		if (!ok1 || ok2) && !tp.init {
			t.Fatalf("%s: groups inside deep nesting: the real one's limits are not as expected", tp.name)
		}
	}
}

func pbPanics(f func()) (p bool) {
	defer func() {
		if recover() != nil {
			p = true
		}
	}()
	f()
	return false
}

// pbStuck runs f in a goroutine of its own and reports whether it blocked forever in an empty
// select (a model's not-modelled point, models/README.md) rather than returning or panicking: that
// goroutine's state in the runtime's goroutine dump. A stuck goroutine is never released.
func pbStuck(f func()) bool {
	ids := make(chan string, 1)
	done := make(chan struct{})
	go func() {
		var b [64]byte
		ids <- strings.Fields(string(b[:runtime.Stack(b[:], false)]))[1]
		defer close(done)
		defer func() { recover() }()
		f()
	}()
	needle := "goroutine " + <-ids + " [select (no cases)"
	for start := time.Now(); time.Since(start) < time.Minute; {
		select {
		case <-done:
			return false
		case <-time.After(time.Millisecond):
		}
		b := make([]byte, 1<<20)
		if strings.Contains(string(b[:runtime.Stack(b, true)]), needle) {
			return true
		}
	}
	panic("pbStuck: f neither returned nor blocked in an empty select")
}

// TestProtoPanics: Unmarshal into a nil *T panics, as the real one does; outside the codec types
// the codec blocks forever (not modelled; the methods' test helper pbModelOf panics instead).
func TestProtoPanics(t *testing.T) {
	for _, tp := range pbTypes() {
		for _, data := range [][]byte{nil, {8, 1}} {
			nilm := pbNil(tp.new())
			wp := pbPanics(func() { proto.Unmarshal(data, nilm) })
			gp := pbPanics(func() { pbUnmarshal(data, nilm) })
			if !wp || !gp {
				t.Fatalf("%s: Unmarshal into nil: real panics %v, codec %v (both should)", tp.name, wp, gp)
			}
		}
	}
	for _, v := range []interface{}{nil, "x", 1, struct{}{}, &struct{}{}} {
		if pbExact && v == nil { // the real Marshal of a nil interface: nil, nil (proto/encode.go:107)
			if b, err := pbMarshal(v); b != nil || err != nil || !pbPanics(func() { pbUnmarshal(nil, v) }) {
				t.Fatalf("the model on a nil interface: %v %v", b, err)
			}
			continue
		}
		if pbExact {
			if !pbPanics(func() { pbMarshal(v) }) || !pbPanics(func() { pbUnmarshal(nil, v) }) {
				t.Fatalf("pbModelOf does not panic on %#v", v)
			}
		} else if !pbStuck(func() { pbMarshal(v) }) || !pbStuck(func() { pbUnmarshal(nil, v) }) {
			t.Fatalf("the codec does not block on %#v", v)
		}
	}
}
'''


def gen_test_go(P, header, go_name, names=None, pbmodel=False):
    """pb_gen_test.go: the tests against the real module (real builds only); with pbmodel, those
    of the same-package methods of `names` (pbmodel_gen_test.go, in the external test package
    go_name, which is `<package>_test`)."""
    std = ['\t"bytes"', '\t"math"', '\t"math/rand"', '\t"os"', '\t"reflect"', '\t"runtime"', '\t"strconv"',
           '\t"strings"']
    if pbmodel:
        std += ['\t"sync"', '\t"sync/atomic"']
    std += ['\t"testing"', '\t"time"']
    if pbmodel:
        std += ['\t"unsafe"']
    tag = "//go:build pbmodel && !goose\n" if pbmodel else "//go:build !rpcmodel && !goose\n"
    lines = [header + tag, f"package {go_name}", "", "import ("] + std + [""]
    pbpkgs = ["google.golang.org/protobuf/encoding/protowire", "google.golang.org/protobuf/proto",
              "google.golang.org/protobuf/reflect/protoreflect"]
    table = ["// pbTypes: the codec's message types.", "func pbTypes() []pbType {",
             "\treturn []pbType{"]
    for n in (P.names if names is None else names):
        table.append(f"\t\t{{name: {go_str(n)}, new: func() proto.Message {{ return &{n}{{}} }}, "
                     f"req: {str(n in P.direct_req).lower()}, init: {str(n in P.needs_init).lower()},")
        cyc = cycle(P, n)
        if cyc:
            table.append("\t\t\tnest:     []string{" + ", ".join(go_str(a) for a, _, _ in cyc) + "},")
            table.append("\t\t\tnestNums: []protowire.Number{" + ", ".join(str(b) for _, b, _ in cyc) + "},")
            table.append("\t\t\tnestWrap: []reflect.Type{" + ", ".join(
                (f"pbTypeOf[*{w}]()" if w else "nil") for _, _, w in cyc) + "},")
        if not P.m[n]:
            table += ["\t\t\tfields: []pbField{},", "\t\t},"]
            continue
        table.append("\t\t\tfields: []pbField{")
        for f in P.m[n]:
            if f.cat == "message":
                ref = f"pbFullName(&{f.kind}{{}})"
            elif f.cat == "enum":
                ref = f"string({f.kind}(0).Descriptor().FullName())"
            else:
                ref = '""'
            wrap = f"pbTypeOf[*{f.wrapper}]()" if f.wrapper else "nil"
            b = lambda v: str(v).lower()
            table.append(f"\t\t\t\t{{{go_str(f.name)}, {f.num}, protoreflect.{pr_kind(f)}, "
                         f"{b(f.rep)}, {b(f.packed)}, {ref}, pbTypeOf[{f.go_type()}](), {b(f.pres)}, "
                         f"{b(f.req)}, {b(f.utf8)}, {go_str(f.oneof or '')}, {go_str(f.holder or '')}, {wrap}}},")
        table += ["\t\t\t},", "\t\t},"]
    table += ["\t}", "}", ""]
    table += ["// pbAllNew: every message type of the codec (all packages), by full name.",
              "var pbAllNew = pbAllNewOf()", "",
              "func pbAllNewOf() map[string]func() proto.Message {",
              "\tm := map[string]func() proto.Message{}"]
    for n in P.names:
        table.append(f"\tm[{go_str(P.full[n])}] = func() proto.Message {{ return &{n}{{}} }}")
    table += ["\treturn m", "}", ""]
    # the oneofs' holder interface types and their wrappers, for random values
    table += ["// pbOneofWrappers: each oneof holder's interface type, with its wrapper types.",
              "var pbOneofWrappers = pbOneofWrappersOf()", "",
              "func pbOneofWrappersOf() map[reflect.Type][]reflect.Type {",
              "\tw := map[reflect.Type][]reflect.Type{}"]
    for n in P.names:
        for h, _, mem in P.oneofs[n]:
            ws = ", ".join(f"pbTypeOf[*{f.wrapper}]()" for f in mem)
            table.append(f"\tw[pbHolderType[{n}]({go_str(h)})] = []reflect.Type{{{ws}}}")
    table += ["\treturn w", "}", ""]
    nums = sorted({f.num for fs in P.m.values() for f in fs} | {unknown_num(P)})
    listed = P.names if names is None else names
    has_strings = any(f.kind == "string" and f.utf8 for n in listed for f in P.m[n])
    has_req = any(n in P.direct_req for n in listed)
    consts = [f"// pbUnknownNum: a field number no codec message has.",
              f"const pbUnknownNum protowire.Number = {unknown_num(P)}", "",
              "// pbNums: the listed field numbers (and pbUnknownNum), for mutations.",
              "var pbNums = []protowire.Number{" + ", ".join(map(str, nums)) + "}", "",
              "// pbHasStrings: some codec message has a UTF-8-checked string field.",
              f"const pbHasStrings = {str(has_strings).lower()}", "",
              "// pbHasRequired: some codec message has a required field.",
              f"const pbHasRequired = {str(has_req).lower()}", "",
              "// pbExact: the same-package methods' tests (the bytes and the message that come with",
              "// an error, unknown fields and size caches compared too).",
              f"const pbExact = {str(pbmodel).lower()}", ""]
    text = "\n".join(table)
    lines += used_imports(P, text, pbpkgs) + [")", ""]
    return "\n".join(lines + consts + table) + TEST_HELPERS + (PBMODEL_HELPERS if pbmodel else "")


def gen_pbmodel_test_go(P, path, header, go_name):
    """pbmodel_gen_test.go for Go package `path` (package go_name): the tests of its message types'
    same-package methods against the real module (build tag pbmodel), in the external test
    package."""
    names = [n for n in P.names if P.pkg[n] == path]
    return gen_test_go(P, header, go_name + "_test", names, pbmodel=True)




PBMODEL_HELPERS = r'''
// --- the same-package methods (pbgen's pbmodel mode)

// pbModelMsg: the methods pbgen's pbmodel mode emits (the proto model's interface,
// models/protobuf-go/proto/model.go).
type pbModelMsg interface {
	PbModelSize(cached bool) int
	PbModelAppend(b []byte, cached bool) ([]byte, error)
	PbModelUnmarshal(b []byte) error
	PbModelClone() interface{}
	PbModelIsInit() bool
	PbModelIsNil() bool
	PbModelReset()
	PbModelSelf() interface{}
	PbModelMerge(src interface{}) bool
}

func pbModelOf(m interface{}) pbModelMsg {
	x, ok := m.(pbModelMsg)
	if !ok {
		panic("not a message of the model")
	}
	return x
}

var pbErrRequired = &pbErrText{"required field not set"}

type pbErrText struct{ s string }

func (e *pbErrText) Error() string { return e.s }

// pbModelMarshal: the proto model's MarshalOptions{UseCachedSize: cached, AllowPartial:
// partial}.MarshalAppend(b, m) (appending) or .Marshal(m) (models/protobuf-go/proto/model.go, its
// composition of the methods, restated: a size pass with the options, a marshal pass reading the
// caches, the required-field check; Marshal's nil or empty result).
func pbModelMarshal(b []byte, m interface{}, cached, partial, appending bool) ([]byte, error) {
	if m == nil {
		if appending {
			return b, nil
		}
		return nil, nil
	}
	x := pbModelOf(m)
	n := x.PbModelSize(cached)
	if cap(b) < len(b)+n {
		g := make([]byte, len(b), pbGrowcap(cap(b), len(b)+n))
		copy(g, b)
		b = g
	}
	out, err := x.PbModelAppend(b, true)
	if err == nil && !partial && !x.PbModelIsInit() {
		err = pbErrRequired
	}
	if !appending && len(out) == 0 && err == nil {
		if x.PbModelIsNil() {
			return nil, nil
		}
		return []byte{}, nil
	}
	return out, err
}

// pbGrowcap: proto/encode.go:223-241's growcap.
func pbGrowcap(oldcap, wantcap int) int {
	if wantcap > oldcap*2 {
		return wantcap
	}
	if oldcap < 1024 {
		return oldcap * 2
	}
	newcap := oldcap
	for 0 < newcap && newcap < wantcap {
		newcap += newcap / 4
	}
	if newcap <= 0 {
		return wantcap
	}
	return newcap
}

func pbMarshal(m interface{}) ([]byte, error) {
	return pbModelMarshal(nil, m, false, false, false)
}

func pbUnmarshal(b []byte, m interface{}) error {
	return pbModelOf(m).PbModelUnmarshal(b)
}

// pbSC: the address of m's size cache, the field protobuf-go's coders and the methods share.
func pbSC(m proto.Message) *int32 {
	f := reflect.ValueOf(m).Elem().FieldByName("sizeCache")
	return (*int32)(unsafe.Pointer(f.UnsafeAddr()))
}

// pbNodes: the distinct messages reachable from m through exported fields (m included), in a
// fixed order.
func pbNodes(m proto.Message) []proto.Message {
	var out []proto.Message
	seen := map[uintptr]bool{}
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Pointer:
			if v.IsNil() {
				return
			}
			if pm, ok := v.Interface().(proto.Message); ok {
				if seen[v.Pointer()] {
					return
				}
				seen[v.Pointer()] = true
				out = append(out, pm)
			}
			walk(v.Elem())
		case reflect.Interface:
			if !v.IsNil() {
				walk(v.Elem())
			}
		case reflect.Struct:
			for i := 0; i < v.NumField(); i++ {
				if v.Type().Field(i).IsExported() {
					walk(v.Field(i))
				}
			}
		case reflect.Slice:
			if v.Type().Elem().Kind() != reflect.Uint8 {
				for i := 0; i < v.Len(); i++ {
					walk(v.Index(i))
				}
			}
		}
	}
	walk(reflect.ValueOf(m))
	return out
}

func pbCaches(ns []proto.Message) []int32 {
	out := make([]int32, len(ns))
	for i, n := range ns {
		out[i] = atomic.LoadInt32(pbSC(n))
	}
	return out
}

func pbSetCaches(ns []proto.Message, cs []int32) {
	for i, n := range ns {
		atomic.StoreInt32(pbSC(n), cs[i])
	}
}

func pbEqCaches(a, b []int32) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

// pbTwin: a random message of type tp twice, built alike (random fields, or a real decoding of
// a mutated encoding: unknown fields included), sharing nothing.
func pbTwin(r *rand.Rand, tp pbType, samples [][]byte) (proto.Message, proto.Message) {
	a, b := tp.new(), tp.new()
	if r.Intn(2) == 0 && len(samples) > 0 {
		data := samples[r.Intn(len(samples))]
		for k := r.Intn(3); k > 0; k-- {
			data = pbMutate(r, data, samples, 0)
		}
		if proto.Unmarshal(data, a) == nil && proto.Unmarshal(data, b) == nil {
			return a, b
		}
		a, b = tp.new(), tp.new()
	}
	s := r.Int63()
	pbRandFill(rand.New(rand.NewSource(s)), reflect.ValueOf(a).Elem(), 0)
	pbRandFill(rand.New(rand.NewSource(s)), reflect.ValueOf(b).Elem(), 0)
	return a, b
}

// TestPbModelSizeClone: Size (default and cached, over garbage caches) and Clone, by real
// protobuf-go and by the methods on twins: the result, every level's size cache after it, and
// (Clone) the copy: exported fields strictly (nil-ness), unknown fields, proto.Equal, caches 0.
func TestPbModelSizeClone(t *testing.T) {
	r := rand.New(rand.NewSource(11))
	types := pbTypes()
	samples := pbSamples(r, 200)
	n := 0
	for _, tp := range types {
		nilm := pbNil(tp.new())
		if c := pbModelOf(nilm).PbModelClone(); reflect.TypeOf(c) != reflect.TypeOf(proto.Clone(nilm)) ||
			!reflect.ValueOf(c).IsNil() || proto.Size(nilm) != pbModelOf(nilm).PbModelSize(false) {
			t.Fatalf("%s: Clone or Size of a typed nil", tp.name)
		}
	}
	for it := 0; it < pbScaled(3000); it++ {
		tp := types[r.Intn(len(types))]
		a, b := pbTwin(r, tp, samples)
		na, nb := pbNodes(a), pbNodes(b)
		if len(na) != len(nb) {
			t.Fatalf("pbTwin: unequal twins")
		}
		if r.Intn(3) == 0 { // garbage caches, alike
			cs := make([]int32, len(na))
			for i := range cs {
				cs[i] = []int32{0, 1, 2, -1, 1 << 20, int32(r.Intn(100))}[r.Intn(6)]
			}
			pbSetCaches(na, cs)
			pbSetCaches(nb, cs)
		}
		cached := r.Intn(2) == 0
		ws := proto.MarshalOptions{UseCachedSize: cached}.Size(a)
		gs := pbModelOf(b).PbModelSize(cached)
		if ws != gs || !pbEqCaches(pbCaches(na), pbCaches(nb)) {
			t.Fatalf("%s: Size (cached %v): real %d caches %v, methods %d caches %v\n%v", tp.name, cached, ws,
				pbCaches(na), gs, pbCaches(nb), a)
		}
		ca := proto.Clone(a)
		cb := pbModelOf(b).PbModelClone().(proto.Message)
		if reflect.TypeOf(ca) != reflect.TypeOf(cb) || !pbEq(reflect.ValueOf(ca), reflect.ValueOf(cb)) ||
			!pbUnknownEq(ca, cb) || !proto.Equal(ca, cb) || !proto.Equal(cb, b) {
			t.Fatalf("%s: Clone:\n real    %v\n methods %v", tp.name, ca, cb)
		}
		for _, c := range pbCaches(pbNodes(cb)) {
			if c != 0 {
				t.Fatalf("%s: Clone copied a size cache", tp.name)
			}
		}
		n++
	}
	t.Logf("%d Size and Clone comparisons", n)
}

// TestPbModelMergeReset: Merge, Reset and CheckInitialized, by real protobuf-go and by the
// methods on twins: Merge of a random source into a random destination of the same type (typed
// nil sources and the destination itself included; a nil destination panics in both), the
// destination compared strictly
// (exported fields with nil-ness, unknown fields, proto.Equal) and the source unchanged; Reset,
// the message compared strictly and its cache 0; CheckInitialized's error-or-not against
// PbModelIsInit (typed nils included). A source of another type: PbModelMerge false, nothing
// changed (protobuf-go panics, a descriptor mismatch; the model blocks there).
func TestPbModelMergeReset(t *testing.T) {
	r := rand.New(rand.NewSource(19))
	types := pbTypes()
	samples := pbSamples(r, 200)
	n := 0
	for _, tp := range types {
		nilm := pbNil(tp.new())
		if (proto.CheckInitialized(nilm) == nil) != pbModelOf(nilm).PbModelIsInit() {
			t.Fatalf("%s: CheckInitialized of a typed nil", tp.name)
		}
		d1, d2 := tp.new(), tp.new()
		if pbPanics(func() { proto.Merge(nilm, d1) }) != pbPanics(func() { pbModelOf(nilm).PbModelMerge(pbModelOf(d2).PbModelSelf()) }) {
			t.Fatalf("%s: Merge into a typed nil", tp.name)
		}
		for _, other := range types {
			if other.name != tp.name && pbModelOf(d2).PbModelMerge(pbModelOf(other.new()).PbModelSelf()) {
				t.Fatalf("%s: PbModelMerge from a %s", tp.name, other.name)
			}
		}
	}
	for it := 0; it < pbScaled(3000); it++ {
		tp := types[r.Intn(len(types))]
		a, b := pbTwin(r, tp, samples)
		sa, sb := pbTwin(r, tp, samples)
		if r.Intn(8) == 0 {
			sa, sb = pbNil(sa), pbNil(sb)
		}
		if (proto.CheckInitialized(a) == nil) != pbModelOf(b).PbModelIsInit() {
			t.Fatalf("%s: CheckInitialized: real %v, methods %v\n%v", tp.name, proto.CheckInitialized(a),
				pbModelOf(b).PbModelIsInit(), a)
		}
		switch r.Intn(3) {
		case 2: // a message merged into itself (its repeated fields doubled, as protobuf-go's)
			proto.Merge(a, a)
			if !pbModelOf(b).PbModelMerge(pbModelOf(b).PbModelSelf()) {
				t.Fatalf("%s: PbModelMerge from itself", tp.name)
			}
			if !pbEq(reflect.ValueOf(a), reflect.ValueOf(b)) || !pbUnknownEq(a, b) || !proto.Equal(a, b) {
				t.Fatalf("%s: Merge into itself:\n real    %v\n methods %v", tp.name, a, b)
			}
		case 0:
			proto.Merge(a, sa)
			if !pbModelOf(b).PbModelMerge(pbModelOf(sb).PbModelSelf()) {
				t.Fatalf("%s: PbModelMerge from its own type", tp.name)
			}
			if !pbEq(reflect.ValueOf(a), reflect.ValueOf(b)) || !pbUnknownEq(a, b) || !proto.Equal(a, b) {
				t.Fatalf("%s: Merge:\n real    %v\n methods %v", tp.name, a, b)
			}
			if !pbEq(reflect.ValueOf(sa), reflect.ValueOf(sb)) || !pbUnknownEq(sa, sb) {
				t.Fatalf("%s: Merge changed its source", tp.name)
			}
		case 1:
			proto.Reset(a)
			pbModelOf(b).PbModelReset()
			if !pbEq(reflect.ValueOf(a), reflect.ValueOf(b)) || !pbUnknownEq(a, b) || !proto.Equal(a, b) ||
				atomic.LoadInt32(pbSC(a)) != 0 || atomic.LoadInt32(pbSC(b)) != 0 {
				t.Fatalf("%s: Reset:\n real    %v\n methods %v", tp.name, a, b)
			}
		}
		n++
	}
	t.Logf("%d Merge, Reset and CheckInitialized comparisons", n)
}

// pbShare: sometimes makes a sub-message reachable twice (a DAG, never a cycle): a message
// field of one node set to another node of its type that does not reach it.
func pbShare(r *rand.Rand, root proto.Message) {
	ns := pbNodes(root)
	for k := r.Intn(3); k > 0 && len(ns) > 1; k-- {
		x := ns[r.Intn(len(ns))]
		y := ns[r.Intn(len(ns))]
		if x == y {
			continue
		}
		reach := false
		for _, z := range pbNodes(x) {
			reach = reach || z == y
		}
		if reach {
			continue
		}
		v := reflect.ValueOf(y).Elem()
		xt := reflect.TypeOf(x)
		for i := 0; i < v.NumField(); i++ {
			f := v.Field(i)
			if !v.Type().Field(i).IsExported() {
				continue
			}
			if f.Type() == xt {
				f.Set(reflect.ValueOf(x))
				return
			}
			if f.Kind() == reflect.Slice && f.Type().Elem() == xt {
				f.Set(reflect.Append(f, reflect.ValueOf(x)))
				return
			}
		}
	}
}

// pbOp: one operation on message m by real protobuf-go (model false) or by the proto model's
// composition of the methods: its bytes (nil-ness kept), its error's class, a size, and a clone.
type pbOpResult struct {
	b     []byte
	isNil bool
	err   string
	n     int
	clone proto.Message
}

func pbOp(op int, m proto.Message, prefix []byte, model bool) pbOpResult {
	var res pbOpResult
	var err error
	pre := func() []byte {
		if prefix == nil {
			return nil
		}
		b := make([]byte, len(prefix), len(prefix)+len(prefix)%3)
		copy(b, prefix)
		return b
	}
	switch op {
	case 0, 1: // Size, cached Size
		o := proto.MarshalOptions{UseCachedSize: op == 1}
		if model {
			res.n = pbModelOf(m).PbModelSize(op == 1)
		} else {
			res.n = o.Size(m)
		}
	case 2, 3, 4: // Marshal, cached Marshal, Marshal with AllowPartial
		o := proto.MarshalOptions{UseCachedSize: op == 3, AllowPartial: op == 4}
		if model {
			res.b, err = pbModelMarshal(nil, m, op == 3, op == 4, false)
		} else {
			res.b, err = o.Marshal(m)
		}
	case 5, 6: // MarshalAppend, cached MarshalAppend
		o := proto.MarshalOptions{UseCachedSize: op == 6}
		if model {
			res.b, err = pbModelMarshal(pre(), m, op == 6, false, true)
		} else {
			res.b, err = o.MarshalAppend(pre(), m)
		}
	case 7: // Clone
		if model {
			res.clone = pbModelOf(m).PbModelClone().(proto.Message)
		} else {
			res.clone = proto.Clone(m)
		}
	}
	res.isNil = res.b == nil
	res.err = pbErrClass(err)
	return res
}

var pbOpNames = []string{"Size", "cached Size", "Marshal", "cached Marshal", "AllowPartial Marshal",
	"MarshalAppend", "cached MarshalAppend", "Clone"}

// TestPbModelCache: random interleavings, on shared messages, of operations by real protobuf-go
// and by the methods (each operation run by both, from the same size caches: the real one's
// caches saved, restored for the model's run, and compared after it), of changes to fields at
// any level (stale caches), of garbage written into caches, and of sharing (a sub-message
// reachable twice, so that marshalling one parent re-sizes what another reads with
// UseCachedSize): equal bytes (nil-ness kept), error classes, sizes, clones, and every level's
// size cache after each operation.
func TestPbModelCache(t *testing.T) {
	r := rand.New(rand.NewSource(13))
	types := pbTypes()
	samples := pbSamples(r, 200)
	counts := map[string]int{}
	for it := 0; it < pbScaled(1500); it++ {
		tp := types[r.Intn(len(types))]
		root, _ := pbTwin(r, tp, samples)
		pbShare(r, root)
		for step := 0; step < 16; step++ {
			ns := pbNodes(root)
			switch k := r.Intn(10); {
			case k == 0: // a field changed at some level
				x := ns[r.Intn(len(ns))]
				v := reflect.ValueOf(x).Elem()
				i := r.Intn(v.NumField())
				if v.Type().Field(i).IsExported() {
					pbRandValue(r, v.Field(i), 3)
				}
				counts["change"]++
			case k == 1: // garbage in a cache
				x := ns[r.Intn(len(ns))]
				atomic.StoreInt32(pbSC(x), []int32{0, 1, -1, 2, int32(r.Intn(200)), atomic.LoadInt32(pbSC(x)) + int32(r.Intn(5)) - 2}[r.Intn(6)])
				counts["garbage"]++
			default: // an operation, on the root or a sub-message
				x := root
				if r.Intn(3) == 0 {
					x = ns[r.Intn(len(ns))]
				}
				op := r.Intn(len(pbOpNames))
				var prefix []byte
				if r.Intn(2) == 0 {
					prefix = []byte{0xa, 0xb, 0xc}[:r.Intn(4)]
				}
				before := pbCaches(ns)
				want := pbOp(op, x, prefix, false)
				wantC := pbCaches(ns)
				pbSetCaches(ns, before)
				got := pbOp(op, x, prefix, true)
				gotC := pbCaches(ns)
				if !bytes.Equal(want.b, got.b) || want.isNil != got.isNil || want.err != got.err || want.n != got.n ||
					!pbEqCaches(wantC, gotC) {
					t.Fatalf("%s of %T (step %d):\n real    %x nil %v err %s n %d caches %v\n methods %x nil %v err %s n %d caches %v\n caches before %v\n message %v",
						pbOpNames[op], x, step, want.b, want.isNil, want.err, want.n, wantC, got.b, got.isNil, got.err, got.n, gotC, before, root)
				}
				if op == 7 && (!pbEq(reflect.ValueOf(want.clone), reflect.ValueOf(got.clone)) ||
					!pbUnknownEq(want.clone, got.clone) || !proto.Equal(want.clone, got.clone)) {
					t.Fatalf("Clone of %T:\n real    %v\n methods %v", x, want.clone, got.clone)
				}
				counts[pbOpNames[op]]++
				counts["error "+got.err]++
			}
		}
	}
	t.Logf("operations compared: %v", counts)
}

// TestPbModelConcurrent: real and model Size and Marshal (default and cached) of one shared,
// unmodified message whose caches are fresh, from 8 goroutines: every result is the one
// expected (under -race: the methods read and write the size cache atomically, as protobuf-go).
func TestPbModelConcurrent(t *testing.T) {
	r := rand.New(rand.NewSource(17))
	types := pbTypes()
	for it := 0; it < pbScaled(60); it++ {
		tp := types[r.Intn(len(types))]
		root, _ := pbTwin(r, tp, nil)
		pbShare(r, root)
		wantB, wantE := proto.Marshal(root)
		wantN := proto.Size(root)
		var wg sync.WaitGroup
		bad := make(chan string, 64)
		for g := 0; g < 8; g++ {
			wg.Add(1)
			go func(g int) {
				defer wg.Done()
				for i := 0; i < 40; i++ {
					model := (g+i)%2 == 0
					op := []int{0, 1, 2, 3}[(g*7+i)%4]
					res := pbOp(op, root, nil, model)
					if op < 2 && res.n != wantN || op >= 2 && (!bytes.Equal(res.b, wantB) || res.err != pbErrClass(wantE)) {
						bad <- pbOpNames[op]
					}
				}
			}(g)
		}
		wg.Wait()
		close(bad)
		for b := range bad {
			t.Fatalf("%s: a concurrent %s differed", tp.name, b)
		}
	}
}
'''


def gen_pbtext_test_go(T, path, header, go_name):
    """pbtext_gen_test.go: the text methods of the package's types against the real String()
    (models/pbtexttest; tags pbmodel, for the methods, and pbtextchoose, for both of the choices)."""
    S = T.S
    L = pbgen_core.Local(S, path)
    names = [L(n) for n in S.names if S.pkg[n] == path]
    legacy = [d["go"]["name"] for d in T.legacy.get(path, [])]
    imps = ['\t"testing"', "", '\t"models.lab/pbtexttest"']
    if legacy:
        imps.insert(2, '\tprotov1 "github.com/golang/protobuf/proto"')
    out = []
    if names:
        out += ["func TestPbModelText(t *testing.T) {", f"\tpbtexttest.Run(t, \"{path}\", []pbtexttest.Message{{"]
        out += [f"\t\t&{n}{{}}," for n in names] + ["\t})", "}"]
    if legacy:
        out += ([""] if names else []) + ["func TestPbModelCompactText(t *testing.T) {", f"\tpbtexttest.RunLegacy(t, \"{path}\", []any{{"]
        out += [f"\t\t&{n}{{}}," for n in legacy]
        out += ["\t}, func(m any) string { return protov1.CompactTextString(m.(protov1.Message)) })", "}"]
    return (header + "//go:build pbmodel && pbtextchoose\n\n" + f"package {go_name}\n\nimport (\n" +
            "\n".join(imps) + "\n)\n\n" + "\n".join(out) + "\n")

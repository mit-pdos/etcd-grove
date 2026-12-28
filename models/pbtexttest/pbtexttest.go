//go:build pbtextchoose

// Package pbtexttest is the differential test of pbgen's text mode (models/protobuf/pbgen_text.py), which
// the generated pbtext_gen_test.go files call: a type's PbModelText against its real String() (the
// real protobuf-go: the tag pbmodel adds the methods, it does not replace protobuf-go), for
// protobuf-go's extra space both off and on (internal/detrand's seed, set through its symbol) and the
// model's choices likewise. What is compared: the text, or how it panics (panicOf).
//
// The messages of a type T:
//   - fixed: the nil *T, the zero T, and for each field alone each of its edge values (edges: zero and
//     extreme numbers, declared, negative and undeclared enum numbers, empty, invalid UTF-8 and escaped
//     strings, nil and empty bytes, nil and empty messages, nil list elements, typed nil oneof
//     wrappers, wrappers of nil messages and bytes), and each of the unknown fields of unknowns,
//     well formed and malformed;
//   - random: PBTEXT_RANDOM per type (default 3000), seed PBTEXT_SEED (default 1), of every field at
//     random over the same values, nested, with random unknown fields (one in ten malformed);
//   - the corpus (corpus/*.jsonl, of the message as a tree and the real output for both spacings, or
//     the panic): the real output must still be the recorded one and the model's equal it.
//     PBTEXT_RECORD=DIR writes DIR/<package>.jsonl afresh: per type, random messages that reach new
//     fields, enum defaults, nils, unknown fields and panics.
package pbtexttest

import (
	"embed"
	"encoding/binary"
	"encoding/json"
	"fmt"
	"math"
	"math/rand"
	"os"
	"path/filepath"
	"reflect"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"testing"
	_ "unsafe" // go:linkname

	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/reflect/protoreflect"
	"google.golang.org/protobuf/runtime/protoimpl"

	"models.lab/pbtext"
)

//go:embed corpus
var corpus embed.FS

// randSeed is internal/detrand's seed: Bool() is randSeed%2 == 1.
//
//go:linkname randSeed google.golang.org/protobuf/internal/detrand.randSeed
var randSeed uint64

// Message is a generated message with its text method.
type Message interface {
	protoreflect.ProtoMessage
	String() string
	PbModelText() string
}

// Outcome is a text or a panic.
type Outcome struct {
	Text  string
	Panic string // "" if none
}

// panicOf: a value panic by its value; a runtime error by its text without its numbers (the model
// does not tell protowire's negative error codes apart).
func panicOf(r any) string {
	if e, ok := r.(runtime.Error); ok {
		s, _, _ := strings.Cut(e.Error(), " [")
		return "runtime error: " + s
	}
	return fmt.Sprintf("%T: %v", r, r)
}

// Call is f's outcome.
func Call(f func() string) (o Outcome) {
	defer func() {
		if r := recover(); r != nil {
			o = Outcome{Panic: panicOf(r)}
		}
	}()
	return Outcome{Text: f()}
}

// WithSpace runs f with protobuf-go's and the model's extra space off or on.
func WithSpace(space bool, f func()) {
	old := randSeed
	defer func() { randSeed, pbtext.ChooseForTest = old, false }()
	randSeed, pbtext.ChooseForTest = 0, space
	if space {
		randSeed = 1
	}
	f()
}

// Compare compares real and model at both spacings, and returns the real outcomes.
func Compare(real, model func() string) (o [2]Outcome, err error) {
	for i, space := range []bool{false, true} {
		WithSpace(space, func() {
			r, m := Call(real), Call(model)
			o[i] = r
			if r != m && err == nil {
				err = fmt.Errorf("space %v:\nreal  %q\nmodel %q", space, r, m)
			}
		})
	}
	return o, err
}

func envInt(name string, def int64) int64 {
	if v, err := strconv.ParseInt(os.Getenv(name), 10, 64); err == nil {
		return v
	}
	return def
}

// ---------------------------------------------------------------------------------------------
// Values

// Strings are the edge values of string and bytes fields.
var Strings = []string{"", "a", "k'v", "\x00", "\x01\x1f\x7f", "\"\\\n\r\t", "\x80", "\xff\xfe", "\xc3", "\xe2\x82",
	"\xed\xa0\x80", "\xf4\x90\x80\x80", "\xc0\x80", "\u0080\u009f\u00a0", "h\u00e9\u4e16\U0001f600", "\ufffd", "\U0010ffff",
	"plain text, 0-9 <>{}[]:", "x\xc3\x28y"}

func randString(r *rand.Rand) string {
	switch r.Intn(4) {
	case 0:
		return Strings[r.Intn(len(Strings))]
	case 1:
		return Strings[r.Intn(len(Strings))] + Strings[r.Intn(len(Strings))]
	}
	b := make([]byte, r.Intn(12))
	for i := range b {
		b[i] = byte(r.Intn(256))
		if r.Intn(2) == 0 {
			b[i] = byte(' ' + r.Intn(95))
		}
	}
	return string(b)
}

var ints = []int64{0, 1, -1, 7, 127, 128, math.MaxInt32, math.MinInt32, math.MaxInt64, math.MinInt64}

// unknowns are fixed unknown fields: well formed, then malformed.
func unknowns() (good, bad [][]byte) {
	tag := func(n protowire.Number, t protowire.Type) []byte { return protowire.AppendTag(nil, n, t) }
	cat := func(bs ...[]byte) []byte { return []byte(strings.Join(strs(bs), "")) }
	group := func(n protowire.Number, body ...[]byte) []byte {
		return cat(tag(n, protowire.StartGroupType), cat(body...), tag(n, protowire.EndGroupType))
	}
	v := cat(tag(900, protowire.VarintType), protowire.AppendVarint(nil, math.MaxUint64))
	f32 := cat(tag(901, protowire.Fixed32Type), protowire.AppendFixed32(nil, 0xdeadbeef))
	f64 := cat(tag(902, protowire.Fixed64Type), protowire.AppendFixed64(nil, 0))
	by := cat(tag(903, protowire.BytesType), protowire.AppendBytes(nil, []byte("q\"\xff\n")))
	deep := []byte{}
	for i := 0; i < 50; i++ {
		deep = group(protowire.Number(16+i), deep, v)
	}
	good = [][]byte{v, f32, f64, by, cat(v, f32, f64, by), group(1), group(2047, v, by), group(5, group(6, f32), f64),
		cat(tag(1<<31-1, protowire.VarintType), []byte{0}), cat(tag(900, protowire.VarintType), []byte{0x80, 0x00}),
		cat(tag(3, protowire.StartGroupType), v, []byte{0x9c, 0x80, 0x00}), deep}
	bad = [][]byte{{0x80}, {0x00}, {0x08}, {0x08, 0x80}, {0x0d, 1, 2, 3}, {0x09, 1, 2, 3, 4, 5, 6, 7}, {0x0a}, {0x0a, 5, 'a'},
		{0x0b}, {0x0c}, {0x0e}, {0x0f}, {0x0b, 0x14}, {0x0b, 0x0e, 0x0c}, cat(v, []byte{0x80}), cat(by, []byte{0x0c}),
		{0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x02}, {0x80, 0x80, 0x80, 0x80, 0x40},
		cat(tag(4, protowire.StartGroupType), []byte{0x08, 0x80}, tag(4, protowire.EndGroupType))}
	return good, bad
}

func strs(bs [][]byte) (out []string) {
	for _, b := range bs {
		out = append(out, string(b))
	}
	return out
}

// RandUnknown is random unknown fields: well formed, or mutated (which may still be well formed).
func RandUnknown(r *rand.Rand, malformed bool) []byte {
	b := randFields(r, 3)
	if malformed {
		for k := 1 + r.Intn(2); k > 0; k-- {
			switch i := r.Intn(len(b) + 1); {
			case i == len(b):
				b = append(b, byte(r.Intn(256)))
			case r.Intn(2) == 0:
				b = b[:i]
			default:
				b[i] = byte(r.Intn(256))
			}
		}
	}
	return b
}

func randFields(r *rand.Rand, depth int) []byte {
	b := []byte{}
	for k := r.Intn(4); k > 0; k-- {
		n := protowire.Number(1 + r.Intn(40))
		if r.Intn(4) == 0 {
			n = protowire.Number(1 + r.Int31n(1<<29-1))
		}
		switch t := r.Intn(5); {
		case t == 0:
			b = protowire.AppendVarint(protowire.AppendTag(b, n, protowire.VarintType), r.Uint64()>>uint(r.Intn(64)))
		case t == 1:
			b = binary.LittleEndian.AppendUint32(protowire.AppendTag(b, n, protowire.Fixed32Type), r.Uint32())
		case t == 2:
			b = binary.LittleEndian.AppendUint64(protowire.AppendTag(b, n, protowire.Fixed64Type), r.Uint64())
		case t == 3 && depth > 0:
			b = protowire.AppendTag(b, n, protowire.StartGroupType)
			b = append(b, randFields(r, depth-1)...)
			b = protowire.AppendTag(b, n, protowire.EndGroupType)
		default:
			b = protowire.AppendString(protowire.AppendTag(b, n, protowire.BytesType), randString(r))
		}
	}
	return b
}

// ---------------------------------------------------------------------------------------------
// Messages, by reflection on their Go structs

var messageType = reflect.TypeOf((*protoreflect.ProtoMessage)(nil)).Elem()
var enumType = reflect.TypeOf((*protoreflect.Enum)(nil)).Elem()

func isMessage(t reflect.Type) bool { return t.Kind() == reflect.Pointer && t.Implements(messageType) }

// wrappers are the oneof wrapper types (*W) of message type t that implement its holder field's type.
func wrappers(t reflect.Type, holder reflect.Type) (out []reflect.Type) {
	mi := reflect.New(t.Elem()).Interface().(protoreflect.ProtoMessage).ProtoReflect().Type().(*protoimpl.MessageInfo)
	for _, w := range mi.OneofWrappers {
		if wt := reflect.TypeOf(w); wt.Implements(holder) {
			out = append(out, wt)
		}
	}
	return out
}

// fields are the exported fields of struct type st (the descriptor's fields and oneof holders).
func fields(st reflect.Type) (out []int) {
	for i := 0; i < st.NumField(); i++ {
		if st.Field(i).IsExported() {
			out = append(out, i)
		}
	}
	return out
}

func enumNumbers(t reflect.Type) (out []int64) {
	vs := reflect.Zero(t).Interface().(protoreflect.Enum).Descriptor().Values()
	for i := 0; i < vs.Len(); i++ {
		out = append(out, int64(vs.Get(i).Number()))
	}
	return append(out, -1, -7, 12345, math.MaxInt32, math.MinInt32, 0)
}

// edges are the edge values of a field (or element) of type t, in message type mt.
func edges(mt, t reflect.Type) (out []reflect.Value) {
	add := func(x any) { out = append(out, reflect.ValueOf(x).Convert(t)) }
	switch {
	case t.Kind() == reflect.Interface: // a oneof
		out = append(out, reflect.Zero(t))
		for _, w := range wrappers(mt, t) {
			out = append(out, reflect.Zero(w)) // a typed nil wrapper
			for _, v := range edges(mt, w.Elem().Field(0).Type) {
				o := reflect.New(w.Elem())
				o.Elem().Field(0).Set(v)
				out = append(out, o)
			}
		}
	case isMessage(t):
		out = append(out, reflect.Zero(t), reflect.New(t.Elem()))
	case t.Kind() == reflect.Pointer:
		out = append(out, reflect.Zero(t))
		for _, v := range edges(mt, t.Elem()) {
			p := reflect.New(t.Elem())
			p.Elem().Set(v)
			out = append(out, p)
		}
	case t.Kind() == reflect.Slice && t.Elem().Kind() == reflect.Uint8:
		out = append(out, reflect.Zero(t))
		for _, s := range Strings {
			out = append(out, reflect.ValueOf([]byte(s)))
		}
	case t.Kind() == reflect.Slice:
		out = append(out, reflect.Zero(t), reflect.MakeSlice(t, 0, 0))
		all := reflect.MakeSlice(t, 0, 0)
		for _, v := range edges(mt, t.Elem()) {
			all = reflect.Append(all, v)
			out = append(out, reflect.Append(reflect.MakeSlice(t, 0, 0), v))
		}
		out = append(out, all)
	case t.Kind() == reflect.String:
		for _, s := range Strings {
			add(s)
		}
	case t.Kind() == reflect.Bool:
		add(false)
		add(true)
	case t.Implements(enumType):
		for _, n := range enumNumbers(t) {
			add(int32(n))
		}
	default: // an integer: truncated to its type
		for _, n := range ints {
			add(n)
		}
	}
	return out
}

// randValue is a random value for a field (or element) of type t, in message type mt; bad: malformed
// unknown fields are allowed in it.
func randValue(r *rand.Rand, mt, t reflect.Type, depth int, bad bool) reflect.Value {
	switch {
	case t.Kind() == reflect.Interface:
		ws := wrappers(mt, t)
		if r.Intn(5) == 0 || len(ws) == 0 {
			return reflect.Zero(t)
		}
		w := ws[r.Intn(len(ws))]
		if r.Intn(20) == 0 {
			return reflect.Zero(w)
		}
		o := reflect.New(w.Elem())
		o.Elem().Field(0).Set(randValue(r, mt, w.Elem().Field(0).Type, depth, bad))
		return o
	case isMessage(t):
		if r.Intn(6) == 0 {
			return reflect.Zero(t)
		}
		m := reflect.New(t.Elem())
		if depth > 0 {
			fill(r, m, depth-1, bad)
		}
		return m
	case t.Kind() == reflect.Pointer:
		if r.Intn(3) == 0 {
			return reflect.Zero(t)
		}
		p := reflect.New(t.Elem())
		p.Elem().Set(randValue(r, mt, t.Elem(), depth, bad))
		return p
	case t.Kind() == reflect.Slice && t.Elem().Kind() == reflect.Uint8:
		if r.Intn(6) == 0 {
			return reflect.Zero(t)
		}
		return reflect.ValueOf([]byte(randString(r)))
	case t.Kind() == reflect.Slice:
		if r.Intn(4) == 0 {
			return reflect.Zero(t)
		}
		s := reflect.MakeSlice(t, 0, 0)
		for k := r.Intn(4); k > 0; k-- {
			s = reflect.Append(s, randValue(r, mt, t.Elem(), depth, bad))
		}
		return s
	case t.Kind() == reflect.String:
		return reflect.ValueOf(randString(r)).Convert(t)
	case t.Kind() == reflect.Bool:
		return reflect.ValueOf(r.Intn(2) == 0).Convert(t)
	case t.Implements(enumType):
		ns := enumNumbers(t)
		return reflect.ValueOf(int32(ns[r.Intn(len(ns))])).Convert(t)
	}
	n := ints[r.Intn(len(ints))]
	if r.Intn(2) == 0 {
		n = int64(r.Uint64() >> uint(r.Intn(64)))
	}
	return reflect.ValueOf(n).Convert(t)
}

// Fill sets m's fields at random, nested to depth; malformed: malformed unknown fields are allowed.
func Fill(r *rand.Rand, m protoreflect.ProtoMessage, depth int, malformed bool) {
	fill(r, reflect.ValueOf(m), depth, malformed)
}

// fill sets the fields of the struct *m at random: few of them in a message of many (the density
// changes from message to message), so that nested messages are reached in small ones too.
func fill(r *rand.Rand, m reflect.Value, depth int, bad bool) {
	st := m.Type().Elem()
	fs := fields(st)
	p := 1 + r.Intn(len(fs)+1)
	for _, i := range fs {
		if r.Intn(p) == 0 {
			m.Elem().Field(i).Set(randValue(r, m.Type(), st.Field(i).Type, depth, bad))
		}
	}
	if x, ok := m.Interface().(protoreflect.ProtoMessage); ok && r.Intn(4) == 0 {
		x.ProtoReflect().SetUnknown(RandUnknown(r, bad && r.Intn(3) == 0))
	}
}

// ---------------------------------------------------------------------------------------------
// The corpus's messages: a message as a JSON tree that keeps every nil and every byte

const (
	unknownKey = "?unknown"
	nilWrapper = "?nil"
)

func encode(v reflect.Value) any {
	t := v.Type()
	switch {
	case t.Kind() == reflect.Interface:
		if v.IsNil() {
			return nil
		}
		w := v.Elem()
		if w.IsNil() {
			return map[string]any{w.Type().Elem().Name(): nilWrapper}
		}
		return map[string]any{w.Type().Elem().Name(): []any{encode(w.Elem().Field(0))}}
	case isMessage(t) || (t.Kind() == reflect.Pointer && t.Elem().Kind() == reflect.Struct):
		if v.IsNil() {
			return nil
		}
		out := map[string]any{}
		for _, i := range fields(t.Elem()) {
			if f := v.Elem().Field(i); !f.IsZero() {
				out[t.Elem().Field(i).Name] = encode(f)
			}
		}
		if x, ok := v.Interface().(protoreflect.ProtoMessage); ok && len(x.ProtoReflect().GetUnknown()) > 0 {
			out[unknownKey] = strconv.QuoteToASCII(string(x.ProtoReflect().GetUnknown()))
		}
		return out
	case t.Kind() == reflect.Pointer:
		if v.IsNil() {
			return nil
		}
		return encode(v.Elem())
	case t.Kind() == reflect.Slice && t.Elem().Kind() == reflect.Uint8:
		if v.IsNil() {
			return nil
		}
		return strconv.QuoteToASCII(string(v.Bytes()))
	case t.Kind() == reflect.Slice:
		if v.IsNil() {
			return nil
		}
		out := []any{}
		for i := 0; i < v.Len(); i++ {
			out = append(out, encode(v.Index(i)))
		}
		return out
	case t.Kind() == reflect.String:
		return strconv.QuoteToASCII(v.String())
	case t.Kind() == reflect.Bool:
		return v.Bool()
	case v.CanInt():
		return strconv.FormatInt(v.Int(), 10)
	}
	return strconv.FormatUint(v.Uint(), 10)
}

func unquote(x any) string {
	s, err := strconv.Unquote(x.(string))
	if err != nil {
		panic(err)
	}
	return s
}

func decode(mt, t reflect.Type, x any) reflect.Value {
	if x == nil {
		return reflect.Zero(t)
	}
	switch {
	case t.Kind() == reflect.Interface:
		for name, y := range x.(map[string]any) {
			for _, w := range wrappers(mt, t) {
				if w.Elem().Name() != name {
					continue
				}
				if y == nilWrapper {
					return reflect.Zero(w)
				}
				o := reflect.New(w.Elem())
				o.Elem().Field(0).Set(decode(mt, w.Elem().Field(0).Type, y.([]any)[0]))
				return o
			}
		}
		panic(fmt.Sprintf("corpus: no wrapper for %v", x))
	case t.Kind() == reflect.Pointer && t.Elem().Kind() == reflect.Struct:
		m := reflect.New(t.Elem())
		for name, y := range x.(map[string]any) {
			if name == unknownKey {
				m.Interface().(protoreflect.ProtoMessage).ProtoReflect().SetUnknown([]byte(unquote(y)))
				continue
			}
			f := m.Elem().FieldByName(name)
			f.Set(decode(t, f.Type(), y))
		}
		return m
	case t.Kind() == reflect.Pointer:
		p := reflect.New(t.Elem())
		p.Elem().Set(decode(mt, t.Elem(), x))
		return p
	case t.Kind() == reflect.Slice && t.Elem().Kind() == reflect.Uint8:
		return reflect.ValueOf([]byte(unquote(x)))
	case t.Kind() == reflect.Slice:
		s := reflect.MakeSlice(t, 0, 0)
		for _, y := range x.([]any) {
			s = reflect.Append(s, decode(mt, t.Elem(), y))
		}
		return s
	case t.Kind() == reflect.String:
		return reflect.ValueOf(unquote(x)).Convert(t)
	case t.Kind() == reflect.Bool:
		return reflect.ValueOf(x.(bool)).Convert(t)
	case reflect.Zero(t).CanInt():
		n, err := strconv.ParseInt(x.(string), 10, 64)
		if err != nil {
			panic(err)
		}
		return reflect.ValueOf(n).Convert(t)
	}
	n, err := strconv.ParseUint(x.(string), 10, 64)
	if err != nil {
		panic(err)
	}
	return reflect.ValueOf(n).Convert(t)
}

// Case is a line of the corpus.
type Case struct {
	Type    string     `json:"type"`
	Message any        `json:"message"`
	Real    [2]Outcome `json:"real"` // quoted texts: without, with the extra space
}

func quoted(o [2]Outcome) [2]Outcome {
	for i := range o {
		o[i].Text = strconv.QuoteToASCII(o[i].Text)
	}
	return o
}

func corpusName(pkg string) string {
	return strings.NewReplacer("/", "_", ".", "_").Replace(pkg) + ".jsonl"
}

// ---------------------------------------------------------------------------------------------
// The runs

type runner struct {
	t           *testing.T
	pkg         string
	real, model func(m any) string
	fixed, rand int
	corpus      int
	panics      map[string]int
	record      *os.File
	seen        map[string]bool
}

func (x *runner) check(m reflect.Value) [2]Outcome {
	x.t.Helper()
	i := m.Interface()
	before := encode(m)
	o, err := Compare(func() string { return x.real(i) }, func() string { return x.model(i) })
	if err != nil {
		j, _ := json.Marshal(before)
		x.t.Fatalf("%v: %v\nof %s", m.Type(), err, j)
	}
	if !reflect.DeepEqual(before, encode(m)) {
		x.t.Fatalf("%v: the message changed", m.Type())
	}
	if o[0].Panic != "" {
		x.panics[o[0].Panic]++
	}
	return o
}

// features: what a random message reaches, for the choice of the corpus.
func features(prefix string, x any, out map[string]bool) {
	switch x := x.(type) {
	case nil:
		out[prefix+"nil"] = true
	case map[string]any:
		if len(x) == 0 {
			out[prefix+"{}"] = true
		}
		for k, y := range x {
			features(prefix[strings.LastIndex(strings.TrimSuffix(prefix, "."), ".")+1:]+k+".", y, out)
		}
	case []any:
		out[prefix+"len"+strconv.Itoa(min(len(x), 2))] = true
		for _, y := range x {
			features(prefix, y, out)
		}
	default:
		out[prefix+"set"] = true
	}
}

func (x *runner) maybeRecord(m reflect.Value, o [2]Outcome) {
	e := encode(m)
	fs := map[string]bool{"panic" + o[0].Panic: true}
	features(m.Type().Elem().Name()+".", e, fs)
	isNew := false
	for f := range fs {
		if k := m.Type().Elem().Name() + " " + f; !x.seen[k] {
			x.seen[k], isNew = true, true
		}
	}
	if j, err := json.Marshal(Case{m.Type().Elem().Name(), e, quoted(o)}); err != nil {
		x.t.Fatal(err)
	} else if isNew && len(j) < 6000 {
		fmt.Fprintf(x.record, "%s\n", j)
	}
}

func (x *runner) run(protos []any) {
	n := envInt("PBTEXT_RANDOM", 3000)
	r := rand.New(rand.NewSource(envInt("PBTEXT_SEED", 1)))
	good, bad := unknowns()
	types := map[string]reflect.Type{}
	for _, p := range protos {
		t := reflect.TypeOf(p)
		st := t.Elem()
		types[st.Name()] = t
		x.check(reflect.Zero(t))
		x.check(reflect.New(st))
		x.fixed += 2
		for _, i := range fields(st) {
			for _, v := range edges(t, st.Field(i).Type) {
				m := reflect.New(st)
				m.Elem().Field(i).Set(v)
				x.check(m)
				x.fixed++
			}
		}
		if _, ok := p.(protoreflect.ProtoMessage); ok {
			for _, u := range append(append([][]byte{}, good...), bad...) {
				m := reflect.New(st)
				m.Interface().(protoreflect.ProtoMessage).ProtoReflect().SetUnknown(u)
				x.check(m)
				x.fixed++
			}
		}
		for i := int64(0); i < n; i++ {
			m := reflect.New(st)
			fill(r, m, 1+r.Intn(4), r.Intn(4) == 0)
			o := x.check(m)
			x.rand++
			if x.record != nil {
				x.maybeRecord(m, o)
			}
		}
	}
	b, err := corpus.ReadFile("corpus/" + corpusName(x.pkg))
	if err == nil && x.record == nil {
		for _, line := range strings.Split(strings.TrimSuffix(string(b), "\n"), "\n") {
			var c Case
			if err := json.Unmarshal([]byte(line), &c); err != nil {
				x.t.Fatalf("corpus: %v: %s", err, line)
			}
			t, ok := types[c.Type]
			if !ok {
				continue // the package's other run (generated or legacy)
			}
			m := decode(t, t, c.Message)
			if o := quoted(x.check(m)); o != c.Real {
				x.t.Fatalf("corpus: %s: the real String() is not the recorded one:\n%q\nrecorded %q", line, o, c.Real)
			}
			x.corpus++
		}
	}
	var ps []string
	for p, k := range x.panics {
		ps = append(ps, fmt.Sprintf("%d x %s", k, p))
	}
	sort.Strings(ps)
	x.t.Logf("pbtexttest: %s: %d types, %d fixed, %d random, %d corpus messages compared at both spacings; panics: %s",
		x.pkg, len(protos), x.fixed, x.rand, x.corpus, strings.Join(ps, "; "))
}

func newRunner(t *testing.T, pkg string, flags int) *runner {
	x := &runner{t: t, pkg: pkg, panics: map[string]int{}, seen: map[string]bool{}}
	if d := os.Getenv("PBTEXT_RECORD"); d != "" {
		f, err := os.OpenFile(filepath.Join(d, corpusName(pkg)), flags|os.O_CREATE|os.O_WRONLY, 0o644)
		if err != nil {
			t.Fatal(err)
		}
		x.record = f
		t.Cleanup(func() { f.Close() })
	}
	return x
}

// Run tests the text methods of package pkg's generated messages.
func Run(t *testing.T, pkg string, protos []Message) {
	x := newRunner(t, pkg, os.O_TRUNC)
	x.real = func(m any) string { return m.(Message).String() }
	x.model = func(m any) string { return m.(Message).PbModelText() }
	var ps []any
	for _, p := range protos {
		ps = append(ps, p)
	}
	x.run(ps)
}

// RunLegacy tests the compact text methods of its legacy types (pbgen_text.py, THE LEGACY TYPES);
// real is proto.CompactTextString. (After Run, whose corpus file it appends to.)
func RunLegacy(t *testing.T, pkg string, protos []any, real func(m any) string) {
	x := newRunner(t, pkg, os.O_APPEND)
	x.real = real
	x.model = func(m any) string { return m.(interface{ PbModelCompactText() string }).PbModelCompactText() }
	x.run(protos)
}

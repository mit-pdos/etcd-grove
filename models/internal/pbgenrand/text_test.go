package pbgenrand

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"testing"

	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/types/descriptorpb"
)

// textCounts adds up what the text mode's generated tests report (models/pbtexttest).
type textCounts struct{ types, fixed, random, panics int }

var textLogRe = regexp.MustCompile(`pbtexttest: \S+: (\d+) types, (\d+) fixed, (\d+) random, .*panics: (.*)`)

func (c *textCounts) add(out string) {
	for _, m := range textLogRe.FindAllStringSubmatch(out, -1) {
		for i, p := range []*int{&c.types, &c.fixed, &c.random} {
			n, _ := strconv.Atoi(m[i+1])
			*p += n
		}
		for _, k := range regexp.MustCompile(`(\d+) x `).FindAllStringSubmatch(m[4], -1) {
			n, _ := strconv.Atoi(k[1])
			c.panics += n
		}
	}
}

func (c textCounts) String() string {
	return fmt.Sprintf("%d types, %d fixed and %d random messages equal at both spacings, %d of them panics agreed",
		c.types, c.fixed, c.random, c.panics)
}

// TestTextAliases: an enum with two names for a number (allow_alias) is written by the first declared.
func TestTextAliases(t *testing.T) {
	s := newSetup(t)
	dir := t.TempDir()
	s.newModule(t, dir)
	val := func(name string, n int32) *descriptorpb.EnumValueDescriptorProto {
		return &descriptorpb.EnumValueDescriptorProto{Name: proto.String(name), Number: proto.Int32(n)}
	}
	f := refusedFile("al", "proto3", &descriptorpb.DescriptorProto{Name: proto.String("M"),
		Field: []*descriptorpb.FieldDescriptorProto{
			withType(fld("e", 9, descriptorpb.FieldDescriptorProto_TYPE_ENUM, opt), ".al.E"),
			withType(fld("es", 2, descriptorpb.FieldDescriptorProto_TYPE_ENUM, rep), ".al.E")}})
	f.EnumType = []*descriptorpb.EnumDescriptorProto{{Name: proto.String("E"),
		Options: &descriptorpb.EnumOptions{AllowAlias: proto.Bool(true)},
		Value:   []*descriptorpb.EnumValueDescriptorProto{val("Z", 0), val("B", 3), val("A", 3), val("Y", 0), val("N", -1), val("C", 3)}}}
	s.protocGenGo(t, dir, []*descriptorpb.FileDescriptorProto{f}, "")
	tomlPath := filepath.Join(dir, "protobuf.toml")
	must(t, os.WriteFile(tomlPath, []byte("[protobuf]\nimports = { al = \"pbgenrand.tmp/al\" }\nroots = [\"al.M\"]\n"), 0o644))
	run(t, dir, nil, "python3", s.pbgen, tomlPath, dir, "--pbtext")
	out := run(t, dir, nil, "go", "test", "-count=1", "-v", "-tags", "pbmodel pbtextchoose", "./al")
	gen, err := os.ReadFile(filepath.Join(dir, "al", "pbtext_gen.go"))
	must(t, err)
	if strings.Contains(string(gen), `"A"`) || !strings.Contains(string(gen), `"B"`) {
		t.Errorf("not the first name of an alias:\n%s", gen)
	}
	t.Log(textLogRe.FindString(out))
}

const legacyGo = `package lg

type base struct{}

func (*base) Reset()         {}
func (*base) String() string { return "" }
func (*base) ProtoMessage()  {}

type all struct {
	base
	I32 int32   ${protobuf:"varint,7,opt,name=i32,proto3"$}
	I64 int64   ${protobuf:"varint,1,opt,name=i64,proto3"$}
	U32 uint32  ${protobuf:"varint,2,opt,name=u32,proto3"$}
	U64 uint64  ${protobuf:"varint,3,opt,name=u64,proto3"$}
	S32 int32   ${protobuf:"zigzag32,4,opt,name=s32,proto3"$}
	F64 uint64  ${protobuf:"fixed64,5,opt,name=f64,proto3"$}
	B   bool    ${protobuf:"varint,6,opt,name=b,proto3"$}
	S   string  ${protobuf:"bytes,8,opt,name=s,proto3"$}
	Bs  []byte  ${protobuf:"bytes,9,opt,name=bs,proto3"$}
	T   al.Kind ${protobuf:"varint,10,opt,name=t,proto3,enum=al.Kind"$}
}

type rep struct {
	base
	Xs []int64 ${protobuf:"varint,1,rep,name=xs,proto3"$}
}

type ptr struct {
	base
	P *int64 ${protobuf:"varint,1,opt,name=p"$}
}

type sub struct {
	base
	M *all ${protobuf:"bytes,1,opt,name=m,proto3"$}
}

type txt struct {
	base
	X int64 ${protobuf:"varint,1,opt,name=x,proto3"$}
}

func (*txt) MarshalText() ([]byte, error) { return []byte("mine"), nil }

type unk struct {
	base
	X                int64 ${protobuf:"varint,1,opt,name=x,proto3"$}
	XXX_unrecognized []byte
}

type other struct {
	base
	X int64 ${protobuf:"varint,1,opt,name=x,proto3"$}
	Y int64
}

func Keep() []any { return []any{&all{}, &rep{}, &ptr{}, &sub{}, &txt{}, &unk{}, &other{}} }
`

// TestTextLegacy: a struct of every kind of field the text mode accepts of a legacy type, against
// golang/protobuf's CompactTextString; and legacy types outside the subset, refused.
func TestTextLegacy(t *testing.T) {
	s := newSetup(t)
	dir := t.TempDir()
	s.newModule(t, dir)
	al := refusedFile("al", "proto3", &descriptorpb.DescriptorProto{Name: proto.String("M"),
		Field: []*descriptorpb.FieldDescriptorProto{withType(fld("k", 1, descriptorpb.FieldDescriptorProto_TYPE_ENUM, opt), ".al.Kind")}})
	al.EnumType = []*descriptorpb.EnumDescriptorProto{{Name: proto.String("Kind"), Value: []*descriptorpb.EnumValueDescriptorProto{
		{Name: proto.String("K0"), Number: proto.Int32(0)}, {Name: proto.String("K5"), Number: proto.Int32(5)}}}}
	s.protocGenGo(t, dir, []*descriptorpb.FileDescriptorProto{al}, "")
	must(t, os.MkdirAll(filepath.Join(dir, "lg"), 0o755))
	src := strings.NewReplacer("${", "`", "$}", "`", "package lg\n", "package lg\n\nimport \"pbgenrand.tmp/al\"\n").Replace(legacyGo)
	must(t, os.WriteFile(filepath.Join(dir, "lg", "lg.go"), []byte(src), 0o644))
	env := goEnv("GONOSUMDB=*", "GONOSUMCHECK=1", "GOFLAGS=-mod=mod")
	if out, code := runCode(dir, env, "go", "mod", "edit", "-require=github.com/golang/protobuf@v1.5.4"); code != 0 {
		t.Fatal(out)
	}
	gen := func(types ...string) (string, int) {
		tomlPath := filepath.Join(dir, "protobuf.toml")
		q := []string{}
		for _, x := range types {
			q = append(q, strconv.Quote("lg."+x))
		}
		must(t, os.WriteFile(tomlPath, []byte("[protobuf]\nimports = { al = \"pbgenrand.tmp/al\", lg = \"pbgenrand.tmp/lg\" }\n"+
			"roots = [\"al.M\"]\n[legacy]\ntypes = ["+strings.Join(q, ", ")+"]\nkeep = [\"lg.Keep\"]\n"), 0o644))
		return runCode(dir, env, "python3", s.pbgen, tomlPath, dir, "--pbtext")
	}
	out, code := gen("rep", "ptr", "sub", "txt", "unk", "other")
	if code != 2 {
		t.Fatalf("pbgen --pbtext: exit %d, not 2 (refused):\n%s", code, out)
	}
	for _, want := range []string{"lg.rep: field xs: repeated int64", "lg.ptr: field p: optional int64", "lg.sub: field m: optional message",
		"lg.txt: a MarshalText method", "lg.unk: unknown fields", "lg.other: unknown fields, hidden or other exported"} {
		if !strings.Contains(out, want) {
			t.Errorf("the refusal does not say %q:\n%s", want, out)
		}
	}
	if out, code = gen("all"); code != 0 {
		t.Fatalf("pbgen --pbtext: exit %d:\n%s", code, out)
	}
	out, code = runCode(dir, env, "go", "test", "-count=1", "-v", "-tags", "pbmodel pbtextchoose", "./lg")
	if code != 0 || textLogRe.FindString(out) == "" {
		t.Fatalf("exit %d:\n%s", code, out)
	}
	t.Log(textLogRe.FindString(out))
}

// TestTextRefusals: what the text mode refuses that the pbmodel mode takes: google.protobuf.Any. (What
// both refuse, maps, floats, groups, extensions, editions: TestRefusals, the same Schema.)
func TestTextRefusals(t *testing.T) {
	s := newSetup(t)
	dir := t.TempDir()
	s.newModule(t, dir)
	must(t, os.MkdirAll(filepath.Join(dir, "x"), 0o755))
	must(t, os.WriteFile(filepath.Join(dir, "x", "x.go"), []byte("package x\n\nimport _ \"google.golang.org/protobuf/types/known/anypb\"\n"), 0o644))
	tomlPath := filepath.Join(dir, "protobuf.toml")
	must(t, os.WriteFile(tomlPath, []byte("[protobuf]\nimports = { anypb = \"google.golang.org/protobuf/types/known/anypb\" }\n"+
		"roots = [\"anypb.Any\"]\n"), 0o644))
	out, code := runCode(dir, nil, "python3", s.pbgen, tomlPath, dir, "--pbtext")
	if code != 2 || !strings.Contains(out, "message google.protobuf.Any: expanded through the registry") {
		t.Fatalf("exit %d, not 2 (refused):\n%s", code, out)
	}
}

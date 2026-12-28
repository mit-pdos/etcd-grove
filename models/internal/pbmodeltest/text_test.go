//go:build pbtextchoose

package pbmodeltest

import (
	"math/rand"
	"testing"

	"google.golang.org/protobuf/encoding/prototext"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/reflect/protoregistry"
	"google.golang.org/protobuf/types/descriptorpb"

	"models.lab/internal/pbdifftest/pb"
	"models.lab/internal/pbdifftest/xpb"
	"models.lab/pbtexttest"
)

// TestText: the generated String() (protoimpl.X.MessageStringOf, prototext's MarshalOptions.Format) of
// random messages, malformed unknown fields included, at both of internal/detrand's spacings; and of nil
// messages. The panics are compared too.
func TestText(t *testing.T) {
	tr := &transcript{name: "text"}
	r := rand.New(rand.NewSource(1))
	for _, space := range []bool{false, true} {
		pbtexttest.WithSpace(space, func() {
			for i := 0; i < 3000; i++ {
				m := newOf(r).(pbtexttest.Message)
				pbtexttest.Fill(r, m, 0, i%4 == 0)
				o := pbtexttest.Call(m.String)
				tr.printf("%T: %q %s", m, o.Text, o.Panic)
			}
			tr.printf("typed nil: %q", (*pb.Args)(nil).String())
			tr.printf("typed nil: %q", (*xpb.Kinds)(nil).String())
			tr.printf("nil: %q", prototext.MarshalOptions{}.Format(nil))
		})
	}
	tr.save(t)
}

// TestTextNotModelled: what the model's Format does not model is stuck there, and works in protobuf-go.
func TestTextNotModelled(t *testing.T) {
	want := "ok"
	if modelBuild {
		want = "stuck"
	}
	for name, f := range map[string]func(){
		"String of a type without the method": func() { _ = (&descriptorpb.FileDescriptorProto{}).String() },
		"Multiline":                           func() { _ = prototext.MarshalOptions{Multiline: true}.Format(&pb.Args{A: 1}) },
		"Indent":                              func() { _ = prototext.MarshalOptions{Indent: " "}.Format(&pb.Args{A: 1}) },
		"EmitASCII":                           func() { _ = prototext.MarshalOptions{EmitASCII: true}.Format(&pb.Args{A: 1}) },
		"Resolver":                            func() { _ = prototext.MarshalOptions{Resolver: resolver{}}.Format(&pb.Args{A: 1}) },
		"prototext.Format":                    func() { _ = prototext.Format(proto.Message(&pb.Args{A: 1})) },
	} {
		if o := outcome(f); o != want {
			t.Errorf("%s: %s, want %s", name, o, want)
		}
	}
}

type resolver struct{ *protoregistry.Types }

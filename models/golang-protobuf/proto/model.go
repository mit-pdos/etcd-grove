// The model of github.com/golang/protobuf v1.5.4's proto package (models/golang-protobuf;
// models/README.md, "The protobuf model"): v1.5.4's files unchanged but MessageV2 (proto.go, marked
// MODEL:), whose v2 messages are returned as they are without protobuf-go's reflection, and
// CompactTextString (text_encode.go, marked MODEL:), which calls the message's generated method; so that
// Merge (proto.go: protoV2.Merge(MessageV2(dst), MessageV2(src)), as in v1.5.4) is the protobuf
// model's Merge (models/protobuf-go/proto/merge.go) of the messages themselves. The other functions
// are v1.5.4's (none of them is translated with its body: Code/github_com/golang/protobuf/proto.toml).
// Evidence: models/internal/pbv1test (run.sh: the same tests against the real v1.5.4 and this model).

package proto

// pbModelCompactText: the method of a legacy message of the text model (pbgen's text mode).
type pbModelCompactText interface {
	PbModelCompactText() string
}

// stuck is the model's not-modelled point (MODEL: not in v1.5.4's proto; models/README.md, "Not
// modelled: stuck"): where the model does not model v1.5.4's behavior it calls stuck (after a comment
// `MODEL: not modelled (stuck): ...`), which has no behavior. Its Lean model is Perennial's
// internal/gomodel.Stuck, `Panic "not modelled"`: a stuck panic, which no recover catches and no WP
// rule steps, so a proof of the program shows that it never gets here. Its Go body blocks forever,
// which the tests detect (models/internal/stuck).
func stuck() {
	select {}
}

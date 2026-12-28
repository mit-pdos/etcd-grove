// MODEL: this file is the model's (models/protobuf-go, a model of google.golang.org/protobuf
// v1.36.12's encoding/prototext package; models/README.md, "The text format"). The rest of the package
// is protobuf-go's, but for MarshalOptions.Format (encode.go).
//
// THE ONE TRUSTED STEP. The shipped binary's Format walks the message by reflection; the model calls the
// method models/protobuf/pbgen.py's text mode writes into the message type's own package
// (pbtext_gen.go), which is verified code. What is trusted is that the two agree: for every message
// type pbgen_text.py accepts (its doc is the claim), Format with Multiline false returns one of the
// strings the method may return, and panics only where the method does.
//
// NOT MODELLED: STUCK (models/README.md, "Not modelled: stuck"). A message whose type has no generated
// method, and options that change the text (Multiline, Indent, EmitASCII, Resolver). Format sets the
// other three itself. Marshal, Unmarshal and the package's Format are protobuf-go's code; only
// MarshalOptions.Format is translated.
package prototext

import (
	"google.golang.org/protobuf/proto"
)

// pbModelText: the method of a message of the text model (pbgen's text mode).
type pbModelText interface {
	PbModelText() string
}

// modelFormat is Format of a message that is not a nil interface: a nil pointer is the method's (it
// returns "<nil>", as Format does of a message that is not IsValid).
func (o MarshalOptions) modelFormat(m proto.Message) string {
	x, ok := m.(pbModelText)
	if !ok || o.Multiline || o.Indent != "" || o.EmitASCII || o.Resolver != nil {
		// MODEL: not modelled (stuck): a message whose type has no text method, or options that change the text
		stuck()
	}
	return x.PbModelText()
}

// stuck is the model's not-modelled point (MODEL: not in protobuf-go; models/README.md, "Not modelled:
// stuck"): its Lean model is Perennial's internal/gomodel.Stuck, as the proto model's stuck.
func stuck() {
	select {}
}

/-
**What a client of a gRPC server sends first**: the HTTP/2 client connection preface (RFC 9113, 3.4). The specs of
`HTTP2()` and `HTTP1()` (`matchers.go`) are written in it. That the clients of a listener send it is no fact of `cmux`: it
is `cmux.sentOk la P cmux.prefaceOk`, a hypothesis on the protocol `P`, which `Match(HTTP1())` takes and whoever knows the
clients proves.
-/
module

public import Proof.github_com.soheilhy.cmux.Defs

@[expose] public section

namespace Perennial
namespace EtcdGrove

/-- `http2.ClientPreface`. -/
def cmux.preface : List w8 := go!"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n"

theorem cmux.preface_length : cmux.preface.length = 24 := by decide

/-- **`R`, sent so far, may be the start of an HTTP/2 connection**: it is a prefix of the preface, or starts with it. -/
def cmux.prefaceOk (R : List w8) : Prop := R <+: cmux.preface ∨ cmux.preface <+: R

end EtcdGrove
end Perennial

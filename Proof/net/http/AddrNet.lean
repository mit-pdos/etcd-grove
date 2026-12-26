/-
**An address reserved for HTTP, on the net extension** (2026-11-24, `notes/decisions.md`, "`http.reserve` fixes the
address's net protocols"; `notes/axiom-review/http-reserve-addrproto.md`; #84 S3, 2026-12-04,
`notes/net-http-multimachine-axioms.md` §1.1). Lean-first.

An address's HTTP protocol `P` is recorded in the net extension's per-address protocols (`httpProtoAtG a P`,
`Boundary.lean`: `addrProto a (httpCliP P) (httpSrvP P)`, opaque protocols with no law, as grpc's
`grpcSrvPI`; `grpcCliPI` has two), set once: a program over the net extension may listen at `a`, accept, dial and read, but
writes nothing on a connection to `a` but the empty write, and what it reads meets an opaque protocol, so tells it
nothing. net/http itself does not run over these protocols: its client and server are the HTTP boundary's axioms,
outside the extension; the protocols record `a`'s HTTP protocol and keep raw net code from answering or sending at
`a`.

* `httpAddrNet a` (persistent): `a`'s net protocols are net/http's, for some HTTP protocol.
* `httpAddrFree a` := `addrClaim a ∗ httpAddrNet a`: the right to listen at `a`, reserved for HTTP: what a member's
  `net.Listen` of its peer address takes (`net.Listen.specHttp`, `Spec/net/ListenHttp.lean`), in place of
  `netAddrFree a`, which setting the protocols consumed (`reserveAddr`, `Axioms.lean`). Nothing gives
  `netAddrLeft a` for such an address, so no program sets `a`'s protocols to its own.
-/
module

public import Proof.net.http.Boundary

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace http

open Iris Iris.BI Net

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors}

variable [hG : HeapGS HasLC.hasLC GF]

/-- **`a`'s net protocols are net/http's** (persistent; see the file header): `a`'s HTTP protocol is some `P`
(`httpProtoAtG`). Set once per address (`addr_set_proto` consumes `a`'s pending set), so no other protocols are
ever `a`'s. (#84 S3, 2026-12-04: until then `addrProto a httpNetCliP httpNetSrvP`, of the constants the opaque
functions `httpCliP`/`httpSrvP` replace.) -/
def httpAddrNet (a : GoString) : IProp GF := iprop(∃ P : Proto GF, httpProtoAtG (Gg := hG.goose_globalGS) a P)

instance httpAddrNet_persistent (a : GoString) : Persistent (httpAddrNet (GF := GF) (hG := hG) a) := by
  unfold httpAddrNet; infer_instance

/-- **The right to listen at `a`, reserved for HTTP** (see the file header): the claim on `a`'s requests and `a`'s net
protocols net/http's. -/
def httpAddrFree (a : GoString) : IProp GF :=
  iprop(addrClaim a ∗ httpAddrNet (hG := hG) a)

/-- `httpAddrFree a`'s net fact. -/
theorem httpAddrFree_net (a : GoString) :
    httpAddrFree (hG := hG) a ⊢ httpAddrFree (hG := hG) a ∗ httpAddrNet (hG := hG) a := by
  unfold httpAddrFree
  iintro ⟨Hc, #Hn⟩
  iframe Hc Hn

end defs

end http
end EtcdGrove
end Perennial

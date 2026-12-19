/-
**`HashByRev`'s vocabulary** (#99, helper "http", 2026-12-19): the request it sends (`hkvHReq`), its body read
as an `io.Reader` with a bound (`hkvBodyReaderOk`, from `respRead_spec` and the protocol's `hkvProtoLen`), and
`newRequestHashKV.law`: `http.NewRequest` at the literal URL `"http://" + host + "/members/hashkv"`, the
`NewRequest_spec` instance `HashByRev` needs. **The law is not proved**: `NewRequest_spec`'s literal form admits
only `/leases` (`Proof/net/http/Boundary.lean`); its widening to `/members/hashkv` waits for E's ruling (#99;
evidence `examples/premisefix/httphost`, whose `paths` include `/members/hashkv`). `HashByRev.wp_proof` takes it
as a hypothesis; nothing links over it until then. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashKVPeerDefs
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.IDStr
public import Perennial.Proof.io.Reader

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

/-- **The request `HashByRev` sends** to `host`: `GET /members/hashkv`, its headers `Content-Type:
application/json` then `X-Etcd-Cluster-ID` (the cluster id's string), its body the request's JSON. -/
abbrev hkvHReq (host : GoString) (cid rev : w64) : http.HReq :=
  ⟨go!"GET", host, hkvPath,
    http.hdrSet (http.hdrSet [] go!"Content-Type" go!"application/json") go!"X-Etcd-Cluster-ID" (types.idStr cid),
    hkvReqJson rev⟩

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`http.NewRequest(meth, "http://" + host + "/members/hashkv", body)`** (see the file header): as
`http.NewRequest_spec` at its literal form. -/
def newRequestHashKV.law : Prop :=
  ∀ (meth u : GoString) (body : GoInterface) (K : http.Body) (host : GoString),
    u = go!"http://" ++ host ++ hkvPath → http.urlHostOk host → (meth = go!"POST" ∨ meth = go!"GET") →
    ⊢ {{ http.bodyHas (GF := GF) body K }}
        (App (App (App (Val (@! _root_.Perennial.net.http.NewRequest)) (Val #meth)) (Val #u))
          (Val #body))
      {{ (r : Loc), RET (PairV #r #GoInterface.nil);
          http.reqOwn r ⟨meth, host, hkvPath, [], K.bytes⟩ ∗ http.reqStream r K }}

/-- What an error of a response body's `Read` means: its `Error()` returns, it was a `Read`'s of `rd`, and at
`io.EOF` (`eof`), for a method but `HEAD`/`CONNECT`, the handler wrote what was read, whole. -/
def hkvBodyE (H : http.HttpNet GF) (rd : GoInterface) (R : http.HReq) (γk : GName) (st : w64)
    (eof : GoInterface) (r : List w8) (err : GoInterface) : IProp GF :=
  iprop(http.errStrOk err ∗ http.readErrOf rd err ∗
    □ (⌜err = eof ∧ R.meth ≠ go!"HEAD" ∧ R.meth ≠ go!"CONNECT"⌝ → □ (H.proto R.host).resp R γk st r))

/-- **A response body whose answers are short is a bounded `io.Reader`**: its state the body's reader with what
was read shorter than `2^60` bytes (what `io.ReadAll.spec` asks), its errors `hkvBodyE`'s. -/
theorem hkvBodyReaderOk (H : http.HttpNet GF) (hRead : http.respRead_spec H)
    (ri : GoInterfaceOk) (R : http.HReq) (γk : GName) (st : w64) (eof : GoInterface)
    (hB : ∀ w, (H.proto R.host).resp R γk st w ⊢ ⌜w.length < 2 ^ 60⌝) :
    globalAddr _root_.Perennial.io.EOF ↦□ eof ⊢
    _root_.Perennial.io.readerOk ri (fun _ _ => True)
      (fun r => iprop(http.respReader H (GoInterface.ok ri) R γk st r ∗ ⌜r.length < 2 ^ 60⌝))
      (hkvBodyE H (GoInterface.ok ri) R γk st eof) := by
  iintro #Heof
  unfold _root_.Perennial.io.readerOk
  imodintro
  iintro %r %p %xs %Φ
  imodintro
  iintro ⟨-, ⟨HS, -⟩, Hp⟩ HΦ
  wp_apply (hRead (GoInterface.ok ri) ri R γk st r p xs eof rfl) $$ [HS Hp]
    as %n %err ⟨%ys, %Hn, #Hw, Hp, HS, #Herr, #Hre, %Hty, Himp⟩
  · iframe HS Hp; iexact Heof
  icases Hw with ⟨%w, %hpre, #Hrw⟩
  ihave %hwl := hB w $$ Hrw
  iapply HΦ
  iexists ys
  iframe Hp
  isplitr
  · ipureintro; exact Hn
  isplitl [HS]
  · simp only []
    iframe HS
    ipureintro
    have := hpre.length_le
    simp only [List.length_append] at this ⊢
    omega
  isplitl
  · unfold _root_.Perennial.io.errAt
    iright
    by_cases hφ : err = eof ∧ R.meth ≠ go!"HEAD" ∧ R.meth ≠ go!"CONNECT"
    · ihave #Hw := Himp $$ %hφ
      imodintro
      unfold hkvBodyE
      iframe Herr Hre
      imodintro
      iintro -
      iexact Hw
    · imodintro
      unfold hkvBodyE
      iframe Herr Hre
      imodintro
      iintro %h
      iexfalso; ipureintro; exact hφ h
  · ipureintro; exact Hty

end defs

end EtcdGrove
end Perennial

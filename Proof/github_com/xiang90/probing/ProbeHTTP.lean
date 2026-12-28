/- Peer probing only needs to read the status and the body. A syntactically
valid peer URL does not establish a registered protocol at that address. -/
module

public import Spec.github_com.xiang90.probing.Worker
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.ProbeAddr

@[expose] public section

noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The additional case needed of NewRequest. Its freshly constructed
request uses Background. Merely owning a request would also allow a
WithContext copy with a caller-supplied context. -/
abbrev probing.literalGET : Prop :=
  ∀ (host u : GoString), http.urlHostOk host →
    u = go!"http://" ++ host ++ go!"/raft/probing" →
    ⊢ {{ http.bodyHas (GF := GF) GoInterface.nil (.fixed []) }}
      (App (App (App (Val (@! _root_.Perennial.net.http.NewRequest))
        (Val #(go!"GET"))) (Val #u)) (Val #GoInterface.nil))
    {{ (r : Loc), RET (PairV #r #GoInterface.nil);
        http.reqOwn r (http.getReq host go!"/raft/probing") ∗ http.reqStream r (.fixed []) ∗
        http.reqCtx r _root_.Perennial.context.backgroundCtxVal }}

theorem probing.getProbe.wp_of_literal
    (hGet : probing.literalGET (GF := GF))
    (hNil : ⊢ http.readerHas (GF := GF) GoInterface.nil []) :
    probing.getProbe.spec (GF := GF) (hG := hG) := by
  intro s hs
  obtain ⟨heq, hhost, _⟩ := probing.probeURL s hs
  iintro %Φ - HΦ
  ihave Hnil := hNil
  wp_apply hGet _ _ hhost heq $$ [Hnil]
  · rw [http.bodyHas_fixed]; iexact Hnil
  iexact HΦ

/-- The client needs no claim about the origin or contents of the reply.
The selected peer has a registered protocol and is reached without a
proxy. Its protocol admits this names-only request. Decode consumes the
returned read permission. -/
abbrev probing.namesGET (fresh : GoInterface → IProp GF) : Prop :=
  ∀ (tr r : Loc) (host : GoString) (P : http.Proto GF), http.urlHostOk host →
    http.namesOnlyReq (http.getReq host go!"/raft/probing") →
    ⊢ {{ http.httpProtoAt host P ∗ http.transportOk tr ∗ http.reqOwn r (http.getReq host go!"/raft/probing") ∗
        http.reqStream r (.fixed []) ∗ http.reqCtx r _root_.Perennial.context.backgroundCtxVal }}
      (App (Val (tr @!! go.GoType.PointerType _root_.Perennial.net.http.Transport.ty @!! go!"RoundTrip")) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
       (⌜err ≠ GoInterface.nil⌝ ∗ http.errStrOk err) ∨
       ⌜err = GoInterface.nil⌝ ∗ ∃ (st : w64) (msg : GoString) (rd : GoInterfaceOk),
         http.respF go!"StatusCode" resp ↦□ st ∗ http.respF go!"Status" resp ↦□ msg ∗
         http.respF go!"Body" resp ↦□ GoInterface.ok rd ∗
         probing.probeBody fresh st rd }}

theorem probing.tripProbe.wp_of_names (fresh : GoInterface → IProp GF)
    (hTrip : probing.namesGET (GF := GF) fresh) :
    probing.tripProbe.spec (GF := GF) (hG := hG) fresh := by
  intro s tr r P hs
  obtain ⟨_, hhost, hn⟩ := probing.probeURL s hs
  iintro %Φ ⟨-, Hok, Haddr, Hreq, Hbody, Hctx⟩ HΦ
  iunfold probing.rtProbeOk at Hok
  icases Hok with ⟨%t, %he, Ht⟩
  injection he with he
  subst tr
  wp_apply (hTrip t r _ P hhost hn) $$ [Haddr Ht Hreq Hbody Hctx] as %resp %err Hres
  · iframe
  iapply HΦ
  icases Hres with (Herr | ⟨%he, %code, %msg, %rd, Hcode, Hmsg, Hrd, Hrights⟩)
  · ileft; iexact Herr
  iright
  isplitr
  · ipureintro; exact he
  iexists code, msg, rd
  iframe

end proof
end Perennial.EtcdGrove

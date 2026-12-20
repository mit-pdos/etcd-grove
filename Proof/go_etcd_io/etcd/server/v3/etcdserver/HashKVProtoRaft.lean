/-
**The raft member's protocol at `/members/hashkv`, with the cluster's answer contract** (#99, helper "http",
2026-12-19). `raftProto (netRh γn)`'s `200` at `hkvPath` carries the network's `hkv` claim of its body
(`Stream.lean`). For a network whose `hkv` is tied to an answer contract `Hk` (`hkvBodyOk Hk`):
* `hkvProtoOkC_raft`: the protocol admits the hashKV handler's answers with `Hk`'s content (`hkvProtoOkC`), given
  `hkvBodyOk Hk ⊢ γn.hkv` (the handler's side);
* `hkvReqAdmit_raft`, `hkvProtoContent_raft`: the corruption checker's client gets its request admitted, and from a
  `200` the content, given `γn.hkv ⊢ hkvBodyOk Hk` (the client's side).
The client's third law, `hkvProtoLen` (every answer at `hkvPath` shorter than `2^60` bytes): (#99 helper "mux",
2026-12-20) `hkvProtoLen_raft`, under the narrowed mux law (`http.muxRedirectNarrow.law`, `raftMuxL`): raft's protocol
bounds every answer there under it (`raftRespOk`), which every proof admitting an answer meets (the muxes by
`http.mux_handlerOk_either`: no redirect at `/members/hashkv` under the law). Until then not proved: the current mux
axiom asks every protocol to admit an unbounded `307` at every request the mux does not route, `/members/hashkv` at the
raft transport's own mux included. Untrusted: proved lemmas. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashKVPeerDefs
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.JsonEncHashKVLen

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The raft member's protocol admits the hashKV handler's content answers** (see the file header). -/
theorem hkvProtoOkC_raft (Rh : RaftHttp GF) (Hk : HkvAns GF)
    (htie : ∀ R w, hkvBodyOk Hk R w ⊢ Rh.γn.hkv R w) : hkvProtoOkC (raftProto Rh) Hk := by
  refine ⟨fun R γk st w hp hst _ => ?_, fun R hs hp hk => ?_, fun R γk w hp => ?_, fun R hp hs => ?_⟩
  · have h403 : st ≠ W64 403 := by
      intro h; subst h; simp at hst
    have h410 : st ≠ W64 410 := by
      intro h; subst h; simp at hst
    have h200 : st ≠ W64 200 := by
      intro h; subst h; simp at hst
    iapply (raftProto_resp_hkvAt Rh R γk st w hp h403 h410 (fun _ => by assumption))
    iintro %h
    exact absurd h h200
  · show verHdrOk hs
    left
    apply hdrGet_absent
    intro kv hkv heq
    have h1 := hk kv hkv
    rw [heq] at h1
    revert h1; decide
  · iintro #Hb
    ihave #Hb' := Hb
    iunfold hkvBodyOk at Hb'
    icases Hb' with ⟨%x, %hw, -⟩
    iapply (raftProto_resp_hkvAt Rh R γk (W64 200) w hp (by decide) (by decide)
      (fun _ => hw ▸ hkvJson_length_lt x))
    iintro %_ !>
    iapply (htie R w)
    iexact Hb
  · have h2 := (show snapStreamed R from hs).2.1
    rw [hp] at h2
    revert h2; unfold snapPath hkvPath; decide

/-- **The raft member's protocol takes the checker's request** (`hkvReqAdmit`): a `GET` to `hkvPath` is neither a
pipeline, stream nor snapshot request, nor a lease or promote one, and is not streamed. -/
theorem hkvReqAdmit_raft (Rh : RaftHttp GF) : hkvReqAdmit (raftProto Rh) := by
  intro R hm hp _
  refine ⟨fun hs => ?_, fun γk => ?_⟩
  · have h2 := (show snapStreamed R from hs).2.1
    rw [hp] at h2
    revert h2; unfold snapPath hkvPath; decide
  show ⊢ iprop((⌜R.meth = go!"POST" ∧ R.path = go!"/raft" ∧ clusterHdrOk R.hdr⌝ → pipeReq Rh R γk) ∗
    (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path ∧ clusterHdrOk R.hdr⌝ → streamReq Rh R γk) ∗
    (⌜R.meth = go!"POST" ∧ R.path = snapPath ∧ clusterHdrOk R.hdr⌝ → snapReq Rh R γk) ∗
    ⌜raftLeaseReqOk R⌝ ∗ ⌜raftNoPromote R⌝)
  iintro
  isplitr
  · iintro %h
    exfalso; rw [hm] at h; revert h; simp
  isplitr
  · iintro %h
    exfalso; have h2 := h.2.1; rw [hp] at h2; revert h2; unfold streamPfx hkvPath; decide
  isplitr
  · iintro %h
    exfalso; rw [hm] at h; revert h; simp
  isplitr
  · ipureintro
    intro h; exfalso; rw [hm] at h; revert h; simp
  · ipureintro
    show ¬ go!"/members/promote/" <+: R.path
    rw [hp]; unfold hkvPath; decide

/-- **What the checker's client learns of a `200` at `hkvPath`** (`hkvProtoContent`): the network's `hkv` claim of
its body, which gives the answer contract's. -/
theorem hkvProtoContent_raft (Rh : RaftHttp GF) (Hk : HkvAns GF)
    (htie : ∀ R w, Rh.γn.hkv R w ⊢ hkvBodyOk Hk R w) : hkvProtoContent (raftProto Rh) Hk := by
  intro R γk w hp
  iintro H
  ihave #Hk := raftProto_resp_hkv Rh R γk w hp $$ H
  iapply (htie R w)
  iexact Hk

/-- **Every answer at `hkvPath` is short, under the narrowed mux law** (#99 helper "mux", 2026-12-20; `hkvProtoLen`):
raft's protocol's length clause (`raftProto_resp_hkvLen`). -/
theorem hkvProtoLen_raft (Rh : RaftHttp GF) (hL : raftMuxL (GF := GF)) :
    hkvProtoLen (raftProto Rh) := by
  intro R γk st w hp
  exact raftProto_resp_hkvLen Rh hL R γk st w hp

/-- **A directory's peer addresses serve a network's raft protocol** (persistent; #99, helper "http", 2026-12-19):
every entry of `dir` (any key, the member's own included) is `http://a` of a grammar host `a` (`urlHostOk`) whose
registered protocol is `raftProto (netRh γn)` and which the member dials directly (`http.httpProtoAt`: the protocol
and `proxyOk`). -/
def peerDirOk (γn : NetNames GF) (dir : w64 → List GoString) : IProp GF :=
  iprop(□ ∀ (k : w64) (ep : GoString), ⌜ep ∈ dir k⌝ -∗
    ∃ a : GoString, ⌜ep = go!"http://" ++ a ∧ http.urlHostOk a⌝ ∗ http.httpProtoAt a (raftProto (netRh γn)))

instance peerDirOk_persistent (γn : NetNames GF) (dir : w64 → List GoString) :
    Persistent (peerDirOk γn dir) := by
  unfold peerDirOk; infer_instance

/-- **`getPeerHashKVs`'s premise from the deployment's directory** (#99): every URL list of a map `U` whose lists are
the directory's carries the answer contract `Hk` the network's `hkv` claim gives, given the protocol's length law at
`hkvPath` (`hkvProtoLen`: `hkvProtoLen_raft` under the narrowed mux law, see the file header). The dist deployment's `Hk` is `CorruptionCheck.hkvMemberAns γ γk`. -/
theorem hkvPeersOk_of_dir (γn : NetNames GF) (dir : w64 → List GoString) (Hk : HkvAns GF)
    (htie : ∀ R w, γn.hkv R w ⊢ hkvBodyOk Hk R w) (hlen : hkvProtoLen (raftProto (netRh γn)))
    (U : w64 → Option (List GoString)) (hU : ∀ k us, U k = some us → us = dir k) :
    peerDirOk γn dir ⊢ hkvPeersOk U Hk := by
  have hc : hkvClientOk (raftProto (netRh γn)) Hk :=
    ⟨hkvReqAdmit_raft (netRh γn), hkvProtoContent_raft (netRh γn) Hk htie, hlen⟩
  iintro #Hd
  iunfold hkvPeersOk
  iintro !> %k %us %ep %h
  obtain ⟨hk, hep⟩ := h
  rw [hU k us hk] at hep
  iunfold peerDirOk at Hd
  ihave ⟨%a, %ha, #Hp⟩ := Hd $$ %k %ep %hep
  iexists a, raftProto (netRh γn)
  iframe Hp
  ipureintro
  exact ⟨ha.1, ha.2, hc⟩

end lemmas

end EtcdGrove
end Perennial

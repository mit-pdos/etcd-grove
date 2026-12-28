/-
**The `/members` route at the raft network's protocol** (#85, 2026-12-05; `notes/newpeerhandler-assembly.md`, §5
item 3): `etcdhttp.peerMembersProtoOk_raft`, the raft member's protocol admits what `peerMembersHandler.ServeHTTP`
writes (`405` off `GET`, `400` off `/members`, `200` at `GET /members` with a members body, the handler's three
headers). No trusted text: a proved lemma. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.PeerHandlerDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.PeerMuxDefs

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

/-- **The raft member's protocol admits the members handler's answers**: its `405` (only off `GET`) and `400`
(only off `/members`) are neither `200`, `403` nor `410`, and are not answers to `GET /members`
(`raftProto_resp_of'`); its `200` at `GET /members` carries a body `raftProto`'s `/members` clause allows, is not
to `POST /leases/internal` and not under the stream prefix; its headers carry no `X-Server-Version`. -/
theorem etcdhttp.peerMembersProtoOk_raft (Rh : RaftHttp GF) :
    etcdhttp.peerMembersProtoOk (raftProto Rh) := by
  refine ⟨fun R γk w hm hl => ?_, fun R γk w hp hl hv => ?_, fun R hs hk => ?_,
    fun R γk w hm hp hb he => ?_⟩
  · iapply raftProto_resp_of' <;>
      first
      | decide
      | exact fun h => absurd h.1 hm
      | exact fun _ => hl
      | exact raftLeaseAns_of_ne _ _ _ (by decide) (by decide)
  · iapply raftProto_resp_of' <;>
      first
      | decide
      | exact fun h => absurd h.2 hp
      | exact fun _ => hl
      | exact fun _ => hv
      | exact raftLeaseAns_of_ne _ _ _ (by decide) (by decide)
  · show verHdrOk hs
    left
    apply hdrGet_absent
    intro kv hkv heq
    have h1 := hk kv hkv
    rw [heq] at h1
    revert h1; decide
  · refine raftProto_resp_intro' Rh R γk (W64 200) w ?_
      (fun h => absurd (hp.symm.trans h.2) (by unfold leaseInternalPath membersPath; decide))
      (fun h => absurd (hp.symm.trans h) (by unfold raftHkvPath membersPath; decide)) ?_
    · skip
      refine ⟨fun _ => by decide, by decide, fun _ => ⟨hb, he⟩, fun h => ?_,
        fun h => absurd (hp.symm.trans h) (by unfold raftHkvPath membersPath; decide),
        fun h => absurd (hp.symm.trans h.2) (by unfold raftVersionPath membersPath; decide)⟩
      exfalso
      have h1 := h.1
      rw [hm] at h1
      revert h1; decide
    · iintro %h
      exfalso
      have h2 := h.2
      rw [hp] at h2
      revert h2; unfold streamPfx membersPath; decide

end lemmas

end EtcdGrove
end Perennial

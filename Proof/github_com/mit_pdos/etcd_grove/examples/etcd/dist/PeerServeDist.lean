/- Lean-first (no Rocq counterpart).

etcd's peer handler served on a member machine's peer listener: a theorem from `http.Serve_ok` (#84, 2026-12-04; until
then an interim trust-boundary axiom, `notes/etcd-dist-plan.md`, "Interim transport").
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.PeerServeDist
public import Proof.net.http.Axioms
public import Proof.net.http.MuxLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A member's peer handler served at its peer address, over the address's HTTP protocol** (#84 track A,
2026-12-04; a theorem, `notes/net-http-multimachine-axioms.md` §1.7): `http.Serve_ok` at the raft network's
`HttpNet`, whose protocol at `pa` is `raftProto (netRh γn)`; `httpListenerAt` (a definition since #84 S3) is the open
listener with the address's protocol. The model is `etcdstart.NewMember`'s `go http.Serve(l, s.RaftHandler())`. (#84 S4
track B: the members' proofs take it; the axiom `PeerServe_dist.wp_proof` and the opaque `peerHandlerRaw` are
deleted.) -/
theorem PeerServe_dist.wp_proofG : PeerServe_dist.specG (GF := GF) (hG := hG) := by
  intro pl h pa γn τ
  wp_start_folded as ⟨#Hp, Hl, Hh, Hs⟩
  -- each handler invocation is also lent its goroutine's token (#85 S1)
  ihave Hh := (http.handlerOk_frame (raftHttpNet (netRh γn)) pa (peerReqRes γn τ) threadTok h) $$ Hh
  wp_apply (http.Serve_ok (raftHttpNet (netRh γn)) pl h pa (peerReqRes γn τ)) $$ [Hl Hh Hs] as %err -
  · iframe Hh Hs
    rw [show (raftHttpNet (netRh γn)).proto pa = raftProto (netRh γn) from rfl]
    iunfold http.httpListenerAt
    iframe Hl Hp
  iapply HΦ
  (try itrivial)

end proof

end etcd_dist
end EtcdGrove
end Perennial

end

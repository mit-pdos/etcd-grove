/- Lean-first (no Rocq counterpart).

# The view's watch entry gives the client's per-response laws (#92 watchdist, 2026-12-10)

`watchSrvAtV γk mid R W` (auth off, `S2Interim.lean`) and `authon.watchSrvAtVOn Γ mid R W` (auth on,
`SvcOnDefs.lean`) hold `client.wLawsAt γk W` (`WatchCanon.lean`): the fire law, the compaction law, `histLb`'s
persistence, prefix closure and model facts, and the stream's list `W.nlog`. Projections: what a client of the
service table reads of each response, to move it to the epoch's canonical facts (`client.watchDnT_canon`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.S2Interim
public import Proof.go_etcd_io.etcd.client.v3.WatchCanon

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode

section lawsAt
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [GoLocalContext] [go.Semantics]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The auth-off entry's watch facts meet the client's laws** (its last seven conjuncts but `crevOk`'s
persistence). -/
theorem watchSrvAtV_lawsAt (γk : KVNames) (mid : w64) (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF) :
    watchSrvAtV γk mid R W ⊢ client.wLawsAt γk W := by
  iintro #H
  iunfold watchSrvAtV at H
  icases H with ⟨-, -, #Hf, #Hc, #Hp, #Hpre, #Hm, -, #Hn⟩
  iunfold client.wLawsAt
  isplitl []
  · iexact Hf
  isplitl []
  · iexact Hc
  isplitl []
  · iexact Hp
  isplitl []
  · iexact Hpre
  isplitl []
  · iexact Hm
  iexact Hn

/-- **The auth-on entry's watch facts meet the client's laws** (at the view's KV names). -/
theorem watchSrvAtVOn_lawsAt (Γ : DistView) (mid : w64) (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF) :
    authon.watchSrvAtVOn Γ mid R W ⊢ client.wLawsAt Γ.kv W := by
  iintro #H
  iunfold authon.watchSrvAtVOn at H
  icases H with ⟨-, -, #Hf, #Hc, #Hp, #Hpre, #Hm, -, #Hn⟩
  iunfold client.wLawsAt
  isplitl []
  · iexact Hf
  isplitl []
  · iexact Hc
  isplitl []
  · iexact Hp
  isplitl []
  · iexact Hpre
  isplitl []
  · iexact Hm
  iexact Hn

end lawsAt

end etcd_dist
end EtcdGrove
end Perennial

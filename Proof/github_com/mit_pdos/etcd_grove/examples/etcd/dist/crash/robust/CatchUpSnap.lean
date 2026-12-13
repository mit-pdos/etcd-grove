/- Lean-first (no Rocq counterpart).

# C12 arm B's snapshot is valid (I-S, I-R; walcu, 2026-12-12)

`catchUpWithBackend`'s arm B (etcd fork `8b012706e4ed`, `bootstrap.go:825-839`) writes a snapshot record at the
backend's consistent index `ci` of term `t`, with the conf state `buildConfStateFromV3store` reads from the backend
(`v3ConfStateIs D c`), and restarts raft from it. The snapshot `memSnapMade ci t c []` is valid (`snapshotValid`,
what `bootFixOf_armB` takes): `(ci, t)` is a committed entry (`srvCIPair`), so the committed log up to `ci` is
certified at the voters' conf state (`srv_snap_cert_lb`, registered in the cluster's registry, the snapreg route),
whose conf state the backend's stored members report (`confRowW`: at `ci`, or one conf change ahead, which
`confRowW_arm2_refute` reduces to `ci`'s; the boot-prefix arm excluded by `bootLen ≤ ci`).

Defs tier: a lemma, no proof of a Go function. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapCert
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RaftLoopFreeze
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NodeStart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CIPair
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerRestartCoreDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section snap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **Arm B's snapshot at `(ci, t)` is valid** (see the file header). -/
theorem catchUp_snapValid (γ : SrvRaft) (ci t : w64) (D : backend.Data) (c : ConfStateM)
    (hboot : γ.cl.bootLen ≤ uint.nat ci) (hv3 : v3ConfStateIs D c) :
    srvRaftLogInv (GF := GF) ⟨γ, [], W64 0⟩ ∗ srvCIPair γ.cl ci t ∗
      (∃ m : Membership, (letI := srvStor (GF := GF) γ; confAt γ.cl (uint.nat ci) m) ∗ confRowW γ.cl ci D m) ⊢
      |={⊤}=> snapshotValid γ.cl (memSnapMade ci t c []) ∗
        ⌜uint.nat ci < 2 ^ 61 ∧ c ≠ walCsZero ∧
          (walSrvMr.encSnap ⟨c, ci, t⟩ false).length < 2 ^ 40⌝ := by
  letI := srvStor (GF := GF) γ
  iintro ⟨#Hinv, #Hpair, %m, #Hconf, HrW⟩
  ihave %Hcfg := srvRaftLogInv_cfg (GF := GF) ⟨γ, [], W64 0⟩ $$ Hinv
  ihave #Hinv' := Hinv
  iunfold srvRaftLogInv at Hinv'
  icases Hinv' with ⟨-, #Hcl, -⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨#Hc, -, -, #Hrf, -⟩
  iunfold srvCIPair at Hpair
  icases Hpair with ⟨%l, %e, #Hl, %hle⟩
  obtain ⟨hpos, hle, het⟩ := hle
  ihave %Hsmall := isCommittedLogLb_small γ.cl srvClusterN l $$ [Hrf Hl]
  · iframe Hrf Hl
  have hcl : uint.nat ci ≤ l.length := by have := (List.getElem?_eq_some_iff.mp hle).1; omega
  have h61 : uint.Z ci < 2 ^ 61 := by have := uint_nat_eq ci; omega
  -- the committed log up to `ci`, ending at `t`
  ihave #Hl' : isCommittedLogLb γ.cl (l.take (uint.nat ci)) $$ []
  · iapply isCommittedLogLb_mono γ.cl _ l (List.take_prefix _ _)
    iexact Hl
  have hl' : (l.take (uint.nat ci)).length = uint.nat ci := by rw [List.length_take]; omega
  have hlt : Option.map LogEntry.term (l.take (uint.nat ci)).getLast? = some t := by
    rw [List.getLast?_eq_getElem?, hl', List.getElem?_take_of_lt (by omega), hle]
    simp [het]
  -- the backend's conf state reports the voters' membership
  imod (srv_confAt_eq_simple (GF := GF) ⟨γ, [], W64 0⟩ l (uint.nat ci) m hcl ⊤ (by simp) (by simp))
    $$ [Hinv Hl Hconf] with %Hm
  · iframe Hinv Hl Hconf
  ihave Hcsm : |={⊤}=> ⌜∀ cs, v3ConfStateIs D cs → confStateIs cs (Membership.simple γ.cfg)⌝ $$ [HrW]
  · iunfold confRowW at HrW
    icases HrW with (%H1 | H2 | %H3)
    · imodintro; ipureintro; rw [← Hm]; exact H1
    · iapply (confRowW_arm2_refute (GF := GF) ⟨γ, [], W64 0⟩ ci D ⊤ (by simp) (by simp))
      iframe Hinv H2
    · exfalso; have := H3.1; omega
  imod Hcsm with %Hcsm
  imod (srv_snap_cert_lb (GF := GF) ⟨γ, [], W64 0⟩ (l.take (uint.nat ci)) ci t c γ.cfg h61 (by have := Hcfg.2; omega)
    hl' hlt Hcfg.1 ((GMap.elem_of_subseteq _ _).2 fun _ h => h) (fun _ => rfl) (Hcsm c hv3)) $$ [Hinv Hl'] with #Hcert
  · iframe Hinv Hl'
  imodintro
  isplitl
  rotate_left
  · ipureintro
    have hsize := srv_csF2 c γ.cfg (Hcsm c hv3) Hcfg.1 Hcfg.2 ⟨c, ci, t⟩ rfl
    exact ⟨by omega, hsize.1, hsize.2 false⟩
  iapply snapshotCert_valid γ.cl srvClusterN (memSnapMade ci t c []) (by simp only [memSnapMade]; word) h61
  iframe Hc Hcert

end snap

end Robust
end etcd_dist
end EtcdGrove
end Perennial

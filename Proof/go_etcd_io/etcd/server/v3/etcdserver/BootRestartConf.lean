/-
(bootstrap restart S5, 2026-12-03, seventh session; #34's restart plan, `notes/bootstrap-restart-s5.md`, step 23)
**`buildConfStateFromV3store(cfg.Logger, backend.be)` in `bootstrap`'s restart, after `Finalize`**: the read takes a
reader pool (`bkRPool`) and the membership buckets idle (`rbOwnIn … memberBkts`); `bootstrap` holds the constructor's
post with the tracked buckets idle (`bootNewPostIn`, `Finalize`'s post) and the boot's open token whole (`bootLeft`).
So: the tracked buckets split into the membership ones and the rest (`rbOwnIn_split_compl`), the reader slots into the
pool and its stock (`bootRdToks_split`), the open token into the pool's shares (`bOpen_one_pool`, `bkRPool_intro`);
the read; then everything gathered back, the buckets weakened to `rbOwn` (`rbOwnIn_part`, `rbOwn_split`), into the
pool form `bootOkR` takes (`bootNewPool`). Lean-first; defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootStore
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootFinalizeR
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.buildConfStateFromV3store

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The restart's conf-state read** (see the file header). -/
theorem bootRestart.confState_wp (hBCS : buildConfStateFromV3store.spec (GF := GF) (hG := hG))
    (hT : threadBound GF ≤ backend.rdPoolN) (lg : Loc) (d : mvcc.KBReal) (W Pk : backend.BNames → IProp GF)
    (N : Nat) (D : backend.Data) (hdec : membership.membersDecode (backend.rbData d.P D))
    (hm : d.P.has mvcc.membersBI) (hmr : d.P.has mvcc.membersRemovedBI) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ⌜lg ≠ null⌝ ∗ threadTok ∗
        bootNewPostIn d.γB d.P W Pk (bootLeft N) d.be D none ∗ backend.rbNoClaim d.γB d.P membership.memberBkts }}
      (App (App (Val (@! buildConfStateFromV3store)) (Val #lg))
        (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
          #d.be : GoInterface)))
    {{ (cs : raftpb.ConfState), RET #cs; threadTok ∗ bootNewPool d.γB d.P W Pk (bootLeft N) d.be D ∗
        ∃ keys : List w64,
          ⌜(∀ k, k ∈ keys ↔ ((membership.membersOfBk (backend.rbData d.P D)).1 !! k).isSome) ∧ keys.Nodup ∧
            cs = { (zero_val raftpb.ConfState) with Voters' := cs.Voters', Learners' := cs.Learners' }⌝ ∗
          cs.Voters' ↦* (keys.filter (fun k => !(membership.learnerOfBk (backend.rbData d.P D) k))) ∗
          cs.Learners' ↦* (keys.filter (membership.learnerOfBk (backend.rbData d.P D))) }} := by
  iintro %Φ ⟨#Hpkg, %Hlg, Htok, Hn, #HnNC⟩ HΦ
  iunfold bootNewPostIn at Hn
  icases Hn with ⟨#HBS, HSC, HK, HV, HH, HRB, HRd, HDl, HFk, HSr, HCl, HOk⟩
  ihave #HB := backend.isBackendS_isBackend _ _ _ _ _ _ _ $$ HBS
  icases (backend.rbOwnIn_split_compl d.γB membership.memberBkts (backend.rbData d.P D)).1 $$ HRB
    with ⟨HRm, HRo⟩
  iapply wp_fupd
  imod bootRdToks_split hT ⊤ d.γB d.P d.be $$ HRd with ⟨#HPool, HrT, HrA, HrS⟩
  iunfold bootLeft at HK
  icases HK with ⟨Hwb, HO⟩
  icases (backend.bOpen_one_pool d.γB).1 $$ HO with ⟨HOh, HOp, HOs⟩
  icases backend.bkRPool_intro d.γB d.P d.be $$ [HPool HOp] with ⟨HkP, HO1, HO2⟩
  · iframe HOp; iexact HPool
  wp_apply (hBCS lg d (W d.γB) (Pk d.γB) (fun _ => iprop(True)) (backend.rbData d.P D) hdec hm hmr) $$ [Htok HkP HRm]
    as %cs ⟨HkP, Htok, HRm, Hcs⟩
  · iframe HkP Htok HRm HB HnNC
    ipureintro; exact Hlg
  icases backend.bkRPool_shares d.γB d.P d.be $$ [HkP HO1 HO2] with ⟨-, HOp⟩
  · iframe HkP HO1 HO2
  ihave HO : backend.bOpen d.γB 1 $$ [HOh HOp HOs]
  · iapply (backend.bOpen_one_pool d.γB).2
    iframe HOh HOp HOs
  ihave HRB : backend.rbOwn d.γB (backend.rbData d.P D) $$ [HRm HRo]
  · iapply (backend.rbOwn_split d.γB membership.memberBkts (backend.rbData d.P D)).2
    isplitl [HRm]
    · iapply backend.rbOwnIn_part $$ HRm
    · iapply backend.rbOwnIn_part $$ HRo
  imodintro
  iapply HΦ
  iframe Htok
  isplitr [Hcs]
  rotate_left
  · iExactEq Hcs
    rfl
  iunfold bootNewPool
  iunfold bootNewPoolM
  iframe HBS HSC HV HH HRB HPool HrT HrA HrS HDl HFk HSr HCl HnNC HOk
  iunfold bootLeft
  iframe Hwb HO

end spec

end EtcdGrove
end Perennial

/- Lean-first (no Rocq counterpart).

**What `applyAll.specSnapM (some L)`'s proof takes of the member beyond `SrvLentAt`** (d4-hSC aasnap, 2026-12-11, ported to `lean` 2026-12-12 by the
Member/Start lead; the crash-mode `applyAll`'s snapshot arm, `ApplyAllSnapCrash.lean`), and the bundle's step to the next backend at any removal
facts:

* `srvLentIC.law S cl`: the client's commit-certificate law at the apply protocol's batch lock of any backend at any phys
  names (`applySnapshot.specSnapM (some _)`'s row (a), `kbIcLaw` at `batchLockInv (γ.withPh π) (metaTMR cl π γB P)`),
  as a law of the member's data store `S`. Named so that its discharge can be swapped: from E's P15 2+3 redesign of the
  certificate (#92 7615595371: the certificate indexed by the lineage and phase mark), or d6's `kbIcLaw_srvICF`.
* `srvSnapROL_succ`: `srvSnapRO_succ` (`SnapRO.lean`) at any removal facts `Rm` (the text is the same; `srvSnapRO` is
  `srvSnapROL (snapRmM γm)`, `srvSnapRO_eq_L`).

Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvStore

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The client's certificate law at the apply protocol's lock, for the data store `S`** (I-L, I-S; see the file header;
`applySnapshot.specSnapM (some _)`'s row (a) at every apply names, phys names, backend names, write name and
parameters): what `applyAll.specSnapM (some L)`'s proof takes of the member with `SrvLentAt`.

**Open obligation, owed by the data owner (kveq-data).** Nothing proves this law today: `wp_proofSnapCrash` takes it
inside its premise `hLA`, and the restart's member guarantee (ledger 2026-12-12 (a), amended `91ecb94b7af`: `DM.memOk`)
must deliver it with the four stable conjuncts of `SrvLentAt`. -/
abbrev srvLentIC.law (S : SrvData GF) (cl : Cluster) : Prop :=
  ∀ (γ : ApplyNames) (π : ApplyPhys) (γB : backend.BNames) (gx : GName) (P : backend.BParams),
    ⊢ backend.kbIcLaw γB P (mvcc.api.mvccW gx) (batchLockInv (γ.withPh π) (metaTMR cl π γB P)) S.cl.KBc S.cl.IC

/-- **`srvSnapRO_succ` at any removal facts** (I-S; `SnapRO.lean`'s text with `srvSnapRO … γt` as `srvSnapROL Rm …`):
the bundle at the environment `E'` a snapshot install moves to. -/
theorem srvSnapROL_succ {γ γ' : ApplyNames} {E E' : apply.AEnv GF} (Rm : w64 → IProp GF) (s ci : Loc)
    (γr : ReadNames) (d d' : mvcc.KBReal) (al ast lp cl : Loc)
    (hb : beSucc γ E γ' E') (hkb : E.BkTie = srvBkTie d) (hkb' : E'.BkTie = srvBkTie d')
    (hP : d'.P = d.P)
    (hRO : srvRestShape E' d'.γB cl (srvObjsOn al ast lp cl d'.be (membership.memUrls (memBoot γr.raft.raft.boot)))) :
    (□ (⌜E'.lm ≠ .none⌝ -∗ srvRevokeReg E' d')) ∗ srvSnapROL Rm s ci E γr ∗ srvAlarmStoreAddr s ↦□ al ∗ srvAuthStoreAddr s ↦□ auth.authIface ast ∗
      srvLessorAddr s ↦□ lease.lessorIface lp ∗ srvClusterAddr s ↦□ cl ⊢
    srvSnapROL Rm s ci E' γr := by
  obtain ⟨-, b, P, f, c, RO, RW, γl, γk, γo, PB, rfl⟩ := hb
  iintro ⟨#HregNew, #H, #Hal, #Hau, #Hle, #Hcl⟩
  iunfold srvSnapROL at H
  icases H with ⟨%cfg, %ss, %hk, %lgh, %stp, %γd, %idm, %al0, %ast0, %lp0, %cl0, %ps, %dir, %d0,
    %Hp, #H1, #Hzl, #H2, #H3, #H4, #Hvo, #H5, #H6, #H7, #H8, #H9, #H10, #H11, #H12, #H13, #H14, #H15, #H16, #H17,
    #H18, #H19, #H20, #H21, #H22, #H23, #H24, #Hmtc, #H26, #H27, #H28, #H30, #H31, #H32, #H33, #H34, #H35, -, #H36⟩
  icombine Hal H14 gives %e1
  icombine Hau H15 gives %e2
  icombine Hle H16 gives %e3
  icombine Hcl H17 gives %e4
  simp only [auth.authIface, lease.lessorIface, interface_mkOk_inj] at e2 e3
  obtain ⟨hkb0, hdbo, hmm, hbuq, hsl, hdir, hsop, hbr, hci, hhk, hwf, hlim, hlp, halbi, hmbP,
    -, hrb, hdd, hnf⟩ := Hp
  rw [hkb] at hkb0
  obtain rfl := srvBkTie_inj d d0 hkb0
  have e2' : ast = ast0 := by
    simp only [intoVal_eq_iff, true_and] at e2; first | exact e2 | exact e2.symm
  have e3' : lp = lp0 := by
    simp only [intoVal_eq_iff, true_and] at e3; first | exact e3 | exact e3.symm
  subst al0 cl0 ast0 lp0
  iunfold srvSnapROL
  imodintro
  iexists cfg, ss, hk, lgh, stp, γd, idm, al, ast, lp, cl, ps, dir, d'
  isplitr
  · ipureintro
    refine ⟨hkb', hdbo, hmm, hbuq, hsl, hdir, hsop, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hRO, hrb, hdd, hnf⟩ <;> rw [hP] <;> assumption
  have e5 : (E.onBe b P f c RO RW γl γk γo PB).authMode = E.authMode := rfl
  have e6 : (E.onBe b P f c RO RW γl γk γo PB).RD = E.RD := rfl
  have e7 : (E.onBe b P f c RO RW γl γk γo PB).γ = E.γ := rfl
  have e8 : (E.onBe b P f c RO RW γl γk γo PB).kv = E.kv := rfl
  have e9 : (E.onBe b P f c RO RW γl γk γo PB).lm = E.lm := rfl
  have e10 : (E.onBe b P f c RO RW γl γk γo PB).mt = E.mt := rfl
  iframe HregNew
  rw [e5, e6, e7, e8, e9, e10, hP]
  iframe #

end defs

end EtcdGrove
end Perennial

/- Swap the server backend while its path and permit are checked out to the writer. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplyAll

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvDfCell

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Iris.Std go_etcd_io.etcd.server.v3.etcdserver

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}


variable (s : Loc) (E : apply.AEnv GF) (γs : GName) (path : GoString)
    (Tn : IProp GF) (P : backend.BNames → IProp GF)

/-- Take the backend path and permit before moving the snapshot into place.
The cell keeps the entire field until publication, excluding readers. -/
theorem srvDfCell_swapBegin :
    srvDfCellQ s E.γbe E.γlv γs path Tn P true ∗ bemuP s E.γbe E.γlv 1 ∗ srvBeOwnLent s E lw ∗ £ 1 ⊢
      |={⊤}=> ∃ d : mvcc.KBReal, ⌜E.BkTie = srvBkTie d⌝ ∗
        dghostVar γs (.own (1 : Qp).half) false ∗
        dghostVar E.γbe (.own (1 : Qp).half) (bkKey d) ∗
        dghostVar E.γlv (.own (1 : Qp).half) false ∗
        apply.bkRT d ∗ srvBeRO d ∗ backend.bkRPool d.γB d.P d.be ∗ backend.bOpen d.γB backend.rdOpen ∗
        lendRead lw false ∗ unbumpWit lw ∗
        (∃ J : Fs.Ino, backend.bPathQ d.γB.db path (1 : Qp).half J) ∗ Tn ∗ P d.γB := by
  iintro ⟨#Hc, Hbm, Hbo, Hlc⟩
  iunfold bemuP at Hbm
  icases Hbm with ⟨%d1, Hbe1, Hg1, -, Hop1⟩
  iunfold srvBeOwnLent at Hbo
  icases Hbo with ⟨%d, %Hd, Hbe2, Hg2, #Hro, Hpl, Hrtd, Hlv, -, Hlh, Hub⟩
  icombine Hg1 Hg2 gives %Hag
  obtain ⟨-, Hk1⟩ := Hag
  have hbe : d1.be = d.be := congrArg Prod.snd Hk1
  have hγ : d1.γB = d.γB := congrArg Prod.fst Hk1
  -- (2026-12-05, `/version`'s item 1) the old backend's `bemu` share: open, since the live flag is
  -- still `false` (the apply thread's, `srvBeOwn`)
  icases Hop1 with (Hop1 | #Hlv1)
  rotate_left
  · iexfalso
    ihave %Hf := dghostVar_agree E.γlv false (DFrac.own (1 : Qp).half) true DFrac.discard $$ Hlv Hlv1
    cases Hf
  ihave Hop1 : backend.bOpen d.γB backend.rdOpen $$ [Hop1]
  · iExactEq Hop1; rw [bemuP_QpMul_one, hγ]
  rw [hbe]
  icombine Hbe1 Hbe2 as Hbe
  icases (typedPointsto_half_combine (srvBeAddr s) (srvBeIface d.be) (srvBeIface d.be) 1)
    $$ Hbe with ⟨-, Hbe⟩

  rw [Hk1]
  icombine Hg1 Hg2 as Hg
  imod srvDfCell_writeBegin s E.γbe E.γlv γs path Tn P d _ _ true
    $$ [$Hc $Hg $Hlv $Hbe $Hlc] with ⟨Hg, Hlv, Hs, %d2, %hk, -, Hp, HT, HP⟩
  rw [(bkKey_eq hk).1]
  imodintro
  iexists d
  iframe Hs Hg Hlv Hrtd Hro Hpl Hop1 Hlh Hub HT HP
  isplitr
  · ipureintro; exact Hd
  iExactEq Hp; rfl

/-- Republish the writer and path together with the new backend stock.
The two invariants must be open at once to exclude a checked-out monitor. -/
theorem srvDfCell_swapEnd (γp : WTNames) (d d' : mvcc.KBReal) :
    srvDfCellQ s E.γbe E.γlv γs path Tn P true ∗ srvWTPool E γp ∗
      dghostVar γs (.own (1 : Qp).half) false ∗
      dghostVar E.γbe (.own (1 : Qp).half) (bkKey d) ∗
      dghostVar E.γlv (.own (1 : Qp).half) false ∗
      srvBeDf d' path true ∗ (∃ J : Fs.Ino, backend.bPathQ d'.γB.db path (1 : Qp).half J) ∗ Tn ∗ P d'.γB ∗
      srvBeRO d' ∗ srvWTStockInv γp.cnt d' ∗ apply.bkRT d' ∗ backend.bOpen d'.γB backend.rdOpen ∗ £ 1 ∗ £ 1 ⊢
      |={⊤}=> srvBeAddr s ↦ srvBeIface d.be ∗
        (∃ d2 : mvcc.KBReal, ⌜bkKey d2 = bkKey d⌝ ∗ apply.bkRT d2) ∗
        dghostVar E.γlv (DFrac.own (1 : Qp).half) false ∗
        (srvBeAddr s ↦ srvBeIface d'.be -∗ bemuP s E.γbe E.γlv 1 ∗
          srvBeAddr s ↦{DFrac.own (1 : Qp).half} srvBeIface d'.be ∗
          dghostVar E.γbe (DFrac.own (1 : Qp).half.half) (bkKey d')) := by

  iintro ⟨#Hdf, #Hp, Hs, Hg, Hlv, #Hbe, Hpath, HT, HP, #Hro', #Hs', Hrt', HoN, Hlc, Hlc2⟩
  iunfold srvWTPool at Hp
  iinv Hp with ⟨%a, %d2, >Ha, >Hg3, -, >Hc, Hrt⟩ Hclose
  icombine Hg Hg3 gives %Hag2
  obtain ⟨-, Hk2⟩ := Hag2
  rw [← Hk2]
  icombine Hg3 Hg as Hg
  iunfold srvDfCellQ at Hdf
  have Hdisj := srvDfN_srvWTN
  iinv Hdf with Hb Hclose4
  imod lc_fupd_elim_later (E := (⊤ ∖ ↑srvWTN) ∖ ↑srvDfN) $$ Hlc2 Hb with Hb
  iunfold srvDfBody at Hb
  icases Hb with ⟨%d4, Hg4, Hst⟩
  icombine Hg Hg4 gives %Hag4
  obtain ⟨-, Hk4⟩ := Hag4
  rw [← Hk4]
  icombine Hg Hg4 as Hg
  have hq1 : (1 : Qp).half.half + (1 : Qp).half + (1 : Qp).half.half = 1 :=
    Subtype.ext (by simp only [Qp.val_add, Qp.val_half, Qp.val_one]; grind)
  rw [hq1]
  imod lc_fupd_elim_later (E := (⊤ \ ↑srvWTN) \ ↑srvDfN) $$ Hlc Hrt with Hrt
  icases Hrt with (⟨Hrt, Hmo⟩ | ⟨%q, Hq, -⟩)
  rotate_left
  · iexfalso
    icombine Hg Hq gives %Hv
    obtain ⟨Hv, -⟩ := Hv
    exact absurd (DFrac.valid_own.1 Hv) (Qp_one_add_not_le q)
  icases Hst with (⟨-, Hs1, -, -, -⟩ | ⟨-, Hs1, -, -⟩ | ⟨Hs1, Hw⟩ | #Hc1)
  · -- free: `γs` whole and the writer's half
    iexfalso
    icombine Hs1 Hs gives %Hv
    obtain ⟨Hv, -⟩ := Hv
    exact absurd Hv (dfrac_own_one_op_invalid _)
  · -- lent: `γs` at `true`
    iexfalso
    icombine Hs Hs1 gives %Hv
    obtain ⟨-, Hv⟩ := Hv
    cases Hv
  rotate_left
  · -- closed: the live flag
    iexfalso
    ihave %Hf := dghostVar_agree E.γlv false (DFrac.own (1 : Qp).half) true DFrac.discard $$ Hlv Hc1
    cases Hf
  -- writing: to free at `d'`
  ihave Hs := dghostVar_halves_one γs false $$ [$Hs $Hs1]
  imod dghostVar_update (bkKey d') E.γbe _ $$ Hg with Hg
  icases (dghostVar_split (GF := GF) E.γbe (bkKey d') (DFrac.own (1 : Qp).half)
      (DFrac.own (1 : Qp).half)) $$ [Hg] with ⟨Hgm, Hg⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hg
  icases (dghostVar_split (GF := GF) E.γbe (bkKey d') (DFrac.own (1 : Qp).half.half)
      (DFrac.own (1 : Qp).half.half)) $$ [Hg] with ⟨HgA, HgW⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hg
  icases (dghostVar_split (GF := GF) E.γbe (bkKey d') (DFrac.own (1 : Qp).half.half)
      (DFrac.own (1 : Qp).half.half)) $$ [Hgm] with ⟨Hgm, HgD⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hgm

  imod Hclose4 $$ [HgD Hs Hpath HT HP] with -
  · inext; iunfold srvDfBody; iexists d'; iframe HgD; ileft; iframe Hbe Hs HT HP
    iExactEq Hpath; rfl
  imod Hclose $$ [Ha HgW Hc Hrt' Hmo] with -
  · inext
    iexists a, d'
    iframe Ha HgW Hs' Hc
    isplitr
    · iapply srvWTBk_of_ro $$ Hro'
    ileft; iframe Hrt' Hmo
  imodintro

  rw [← (bkKey_eq Hk4).2]
  iframe Hw Hlv
  isplitl [Hrt]
  · iexists d2; iframe Hrt; ipureintro; exact Hk2.symm
  iintro Hbe
  icases (typedPointsto_half_split (srvBeAddr s) (srvBeIface d'.be) 1).1 $$ Hbe with ⟨Hb1, Hb2⟩
  iframe Hb2 HgA
  iunfold bemuP
  iexists d'
  iframe Hb1 Hgm Hro'
  ileft; rw [bemuP_QpMul_one]; iexact HoN


end lemmas
end EtcdGrove
end Perennial

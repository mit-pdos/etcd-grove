/-
The apply thread across an applied snapshot (D22 receiver epochs, S8d, 2026-10-24;
`notes/snapshot-s8-plan.md`, item 18, W4): lemmas `applySnapshot`'s proof uses, outside the
spec/proof discipline (ghost steps, no code).

* `kv_cert_jump`: the apply thread's KV ghost state (`kvAppliedL`) moves from the applied raft log
  `A` to a longer committed one `A'` (the snapshot image's prefix) in one step, the image's KV model
  certified there (as `kv_cert_step` does one entry at a time).
* `srv_be_swap`: `s.be`'s swap under `bemu`'s write side (S7's "What S8 uses", 1): the current
  backend's ghost variable gathered whole (`bemuP 1`'s half, the apply thread's quarter
  `srvBeOwn`, the write budget's quarter: a session's checked-out part would make more than the
  whole), moved to the new backend, the write budget refilled with its tokens and the monitor's read
  token, the old backend's tokens and the monitor's old token out for the old backend's `Close`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplyAll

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

/-- **The apply thread certifies a longer committed log at once** (D22 receiver epochs, S8d, W4):
from its KV ghost state at the raft log `A` and the KV log `l`, a committed raft log `A'` extending
`A` (the snapshot image's prefix: `dbImage`'s `srvRLogLb`) gives its state at `A'`, the model
`kvModel γk A'` certified, at a length not below every certified one. -/
theorem kv_cert_jump (γ : ServerRaftNames) (γk : KVNames) (E : CoPset) (hE : ↑kvcN ⊆ E)
    (A A' : List EntryModel) (l : mvcc.Log) (hA : A <+: A')
    (hlen : (kvModel γk A').length < 2 ^ 63) :
    ⊢ kvCertInvOff (GF := GF) γ γk -∗ kvAppliedL γ γk A l -∗ srvRLogLb γ A' ={E}=∗
      kvAppliedL γ γk A' (kvModel γk A') := by
  iintro #Hinv Ha #Hlb
  iunfold kvAppliedL at Ha
  icases Ha with ⟨#HA, Hhi, #Hc, %Hl⟩
  subst Hl
  have hpre : kvModel γk A <+: kvModel γk A' := kvModel_prefix _ _ _ hA
  by_cases heq : (kvModel γk A).length = (kvModel γk A').length
  · have he : kvModel γk A = kvModel γk A' := hpre.eq_of_length heq
    imodintro
    iunfold kvAppliedL
    rw [← he]
    iframe Hlb Hhi Hc
    ipureintro; rfl
  · have hlt : (kvModel γk A).length < (kvModel γk A').length := by
      have := hpre.length_le; omega
    iunfold kvCertInvOff at Hinv
    iinv Hinv with >Hi Hclose
    icases Hi with ⟨%C, %hi, %Lb, HC, Hhi', #HLb, %Hok⟩
    ihave %Hhe := ghostVar_agree γk.hi _ _ _ _ $$ Hhi Hhi'
    have hfresh : C.lookup (W64 ((kvModel γk A').length : Int)) = none := by
      cases h : C.lookup (W64 ((kvModel γk A').length : Int)) with
      | none => rfl
      | some l'' =>
        obtain ⟨h1, h2, h3, -⟩ := Hok.1 _ _ h
        have := w64_len_inj _ _ hlen h3 h2
        omega
    imod ghost_map_insert_persist _ (kvModel γk A') hfresh $$ HC with ⟨HC, #He⟩
    imod ghostVar_update_halves (kvModel γk A').length γk.hi _ _ $$ Hhi Hhi' with ⟨Hhi, Hhi'⟩
    ihave %Hcmp := srvRLogLb_prefix γ A' Lb $$ [Hlb HLb]
    · iframe Hlb HLb
    have hold : ∀ n l2, C.lookup n = some l2 → l2.length ≤ (kvModel γk A').length := by
      intro n l2 hn
      have := (Hok.1 n l2 hn).1
      omega
    imod Hclose $$ [HC Hhi'] with -
    · inext
      rcases Hcmp with h | h
      · iexists C.insert (W64 ((kvModel γk A').length : Int)) (kvModel γk A'),
          (kvModel γk A').length, Lb
        iframe HC Hhi' HLb
        ipureintro
        refine ⟨?_, Hok.2⟩
        intro n l2 hn
        rw [GMap.lookup_insert_Some] at hn
        rcases hn with ⟨rfl, rfl⟩ | ⟨-, hn⟩
        · exact ⟨Nat.le_refl _, rfl, hlen, A', h, rfl⟩
        · obtain ⟨-, h2, h3, A'', h4, h5⟩ := Hok.1 n l2 hn
          exact ⟨hold n l2 hn, h2, h3, A'', h4, h5⟩
      · iexists C.insert (W64 ((kvModel γk A').length : Int)) (kvModel γk A'),
          (kvModel γk A').length, A'
        iframe HC Hhi' Hlb
        ipureintro
        refine ⟨?_, Hok.2⟩
        intro n l2 hn
        rw [GMap.lookup_insert_Some] at hn
        rcases hn with ⟨rfl, rfl⟩ | ⟨-, hn⟩
        · exact ⟨Nat.le_refl _, rfl, hlen, A', List.prefix_refl _, rfl⟩
        · obtain ⟨-, h2, h3, A'', h4, h5⟩ := Hok.1 n l2 hn
          exact ⟨hold n l2 hn, h2, h3, A'', h4.trans h, h5⟩
    imodintro
    iunfold kvAppliedL
    iframe Hlb Hhi
    isplitr
    · iunfold kvCert; iright; iexact He
    ipureintro; rfl

/-- **`s.be`'s swap** (D22 receiver epochs, S8d; see the file header): under `bemu`'s write side
(`bemuP s E.γbe E.γlv 1`) with the apply thread's part of `s.be` (`srvBeOwn`), the write budget's
invariant (`srvWTPool`) moved from the current backend `d` (the apply thread's, `E.γ.kb`) to the
new one `d'` (its facts `srvBeRO d'`, its write-back stock `srvWTStockInv γp.cnt d'`, the
storage-version monitor's read token): `s.be` whole (at `d`) and the monitor's old read token out
(the old backend's write-back tokens stay in its stock, M2's item 15; 2026-11-02, the
backend-auth-split stage: with the old backend's pool of readers, for its `Close`), and, once `s.be`
holds `d'`, `bemu`'s lock invariant and the apply
thread's half of `s.be` and quarter of the ghost variable at `d'`. (2026-12-05, `/version`'s item 1) `bemu`'s
open share swaps with them: the new backend's in (one of its pool's), the old one's out (for its `Close`), with the
live flag that refutes the old share's closed case, given back. -/
theorem srv_be_swapRead (s : Loc) (E : apply.AEnv GF) (γp : WTNames) (d' : mvcc.KBReal) :
    srvWTPool E γp ⊢ srvDfOff E.γbe -∗ bemuP s E.γbe E.γlv 1 -∗ srvBeOwnLent s E lw -∗ srvBeRO d' -∗ srvWTStockInv γp.cnt d' -∗
      apply.bkRT d' -∗ backend.bOpen d'.γB backend.rdOpen -∗ £ 1 -∗
      |={⊤}=> ∃ d : mvcc.KBReal, ⌜E.BkTie = srvBkTie d⌝ ∗ srvBeAddr s ↦ srvBeIface d.be ∗
        (∃ d2 : mvcc.KBReal, ⌜bkKey d2 = bkKey d⌝ ∗ apply.bkRT d2) ∗ apply.bkRT d ∗ srvBeRO d ∗
        backend.bkRPool d.γB d.P d.be ∗ backend.bOpen d.γB backend.rdOpen ∗
        dghostVar E.γlv (DFrac.own (1 : Qp).half) false ∗ lendRead lw false ∗ unbumpWit lw ∗
        (srvBeAddr s ↦ srvBeIface d'.be -∗ bemuP s E.γbe E.γlv 1 ∗
          srvBeAddr s ↦{DFrac.own (1 : Qp).half} srvBeIface d'.be ∗
          dghostVar E.γbe (DFrac.own (1 : Qp).half.half) (bkKey d')) := by
  iintro #Hp #Hdf Hbm Hbo #Hro' #Hs' Hrt' HoN Hlc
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
  unfold srvWTPool
  iinv Hp with ⟨%a, %d2, >Ha, >Hg3, -, >Hc, Hrt⟩ Hclose
  icombine Hg2 Hg3 gives %Hag2
  obtain ⟨-, Hk2⟩ := Hag2
  rw [Hk1]
  icombine Hg2 Hg3 as Hg23
  rw [← Hk2]
  icombine Hg1 Hg23 as Hg
  -- (#92 row 6b-1) the defragmentation cell's quarter of `γbe` (`bemuP` holds a quarter since)
  iunfold srvDfOff at Hdf
  have Hdisj := srvDfN_srvWTN
  iinv Hdf with ⟨%d4, >Hg4⟩ Hclose4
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
  icases (typedPointsto_half_combine (srvBeAddr s) (srvBeIface d.be) (srvBeIface d.be) 1)
    $$ Hbe with ⟨-, Hbe⟩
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
  imod Hclose4 $$ [HgD] with -
  · inext; iexists d'; iexact HgD
  imod Hclose $$ [Ha HgW Hc Hrt' Hmo] with -
  · inext
    iexists a, d'
    iframe Ha HgW Hs' Hc
    isplitr
    · iapply srvWTBk_of_ro $$ Hro'
    ileft; iframe Hrt' Hmo
  imodintro
  iexists d
  iframe Hbe Hro Hpl Hop1 Hlv Hlh Hub
  isplitr
  · ipureintro; exact Hd
  isplitl [Hrt]
  · iexists d2; iframe Hrt; ipureintro; exact Hk2.symm
  isplitl [Hrtd]
  · iexact Hrtd
  iintro Hbe
  icases (typedPointsto_half_split (srvBeAddr s) (srvBeIface d'.be) 1).1 $$ Hbe with ⟨Hb1, Hb2⟩
  iframe Hb2 HgA
  iunfold bemuP
  iexists d'
  iframe Hb1 Hgm Hro'
  ileft; rw [bemuP_QpMul_one]; iexact HoN

/-- A caller retaining both quarters recovers the original full loan. -/
theorem srv_be_swap (s : Loc) (E : apply.AEnv GF) (γp : WTNames) (d' : mvcc.KBReal) :
    srvWTPool E γp ⊢ srvDfOff E.γbe -∗ bemuP s E.γbe E.γlv 1 -∗ srvBeOwnLentFull s E lw -∗ srvBeRO d' -∗ srvWTStockInv γp.cnt d' -∗
      apply.bkRT d' -∗ backend.bOpen d'.γB backend.rdOpen -∗ £ 1 -∗
      |={⊤}=> ∃ d : mvcc.KBReal, ⌜E.BkTie = srvBkTie d⌝ ∗ srvBeAddr s ↦ srvBeIface d.be ∗
        (∃ d2 : mvcc.KBReal, ⌜bkKey d2 = bkKey d⌝ ∗ apply.bkRT d2) ∗ apply.bkRT d ∗ srvBeRO d ∗
        backend.bkRPool d.γB d.P d.be ∗ backend.bOpen d.γB backend.rdOpen ∗
        dghostVar E.γlv (DFrac.own (1 : Qp).half) false ∗ lendHalf lw false ∗ unbumpWit lw ∗
        (srvBeAddr s ↦ srvBeIface d'.be -∗ bemuP s E.γbe E.γlv 1 ∗
          srvBeAddr s ↦{DFrac.own (1 : Qp).half} srvBeIface d'.be ∗
          dghostVar E.γbe (DFrac.own (1 : Qp).half.half) (bkKey d')) := by
  iintro #Hp #Hdf Hbm Hbo #Hro' #Hs' Hrt' HoN Hlc
  iunfold srvBeOwnLentFull at Hbo
  icases Hbo with ⟨%bk,%Hbk,Hb,Hg,#Hro,Hpl,Hrd,Hlv,#Hsh,Hlh,Hub⟩
  icases (lendHalf_split lw false).1 $$ Hlh with ⟨Hread,Hother⟩
  ihave Hbo : srvBeOwnLent s E lw $$ [Hb Hg Hpl Hrd Hlv Hread Hub]
  · iunfold srvBeOwnLent
    iexists bk; iframe Hb Hg Hro Hpl Hrd Hlv Hsh Hread Hub
    ipureintro; exact Hbk
  imod srv_be_swapRead (lw := lw) s E γp d' $$ Hp Hdf Hbm Hbo Hro' Hs' Hrt' HoN Hlc
    with ⟨%d,Hd,Hbe,Hrt2,Hrt,Hro,Hpool,Hop,Hlv,Hread,Hub,Hback⟩
  imodintro; iexists d
  iframe Hd Hbe Hrt2 Hrt Hro Hpool Hop Hlv Hub Hback
  iapply (lendHalf_split lw false).2 $$ [$Hread $Hother]

end lemmas

end EtcdGrove
end Perennial

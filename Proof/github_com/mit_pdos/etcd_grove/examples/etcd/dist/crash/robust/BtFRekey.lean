/- Lean-first (no Rocq counterpart).

**The first start's re-key of the carried payload, at `wal.Exist`'s `false`** (#92 C6 (b2), coordinator-E #92 7614541191;
etcd-grove-d4 hSC helper btfs3, 2026-12-11): the data side's `hNoWal` at the real store opens the data store's
invariant and the member invariant there, where code holds `Exist`'s checked WAL witness (`walRWF … (some (i, true,
ic))`, `ic.2 = 0`), the WAL store, the member's fact and `notCrashed`. The member invariant is at its not-born arm (a
born one: the WAL store's lifecycle half at code's fresh state, `compStore_notBornWG`; a crashed one: `notCrashed`), at
the WAL store's phase (`compStore_freshAgreeG`), which is `.none` or `.unsaved` at an unnamed WAL (`Exist`'s `false`);
its tie gives `wal.Create`'s witness `cl.KBnone` (`phaseTie_take`: at `.unsaved`, the named-WAL arm is refuted by the
`Exist` pin, `walCheckedF_noMark`, the created arm by code's unshot handle `walHdlP`). With it the body's carried payload
`KBc0 D D` is re-keyed (`DataCl.KBrekey0`) and the generation's mark `γuk` shot (`dataFirstLife_rekey`), so that the
open (`btfOpenGlue`) takes the keyed payload by the shot; at `∅` nothing is re-keyed.

Go (etcd fork `ffcd2bf6`, `server/etcdserver/bootstrap.go:75-104`): `bootstrapBackend` runs after `wal.Exist` is false
(no WAL, or one whose name is not durable), or after `removeBackendDurably` and `wal.Discard` (no backend: `∅`), so the
payload the open finds is pre-`Create` data or `∅`.

Defs tier: definitions and lemmas, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtFSnapMap
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalFreshOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestartOpen

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

local instance : Inhabited WalFresh := ⟨.none⟩
local instance : Inhabited DbFresh := ⟨.absent⟩

private theorem rk_subDiff {A E M : CoPset} (h1 : A ⊆ E) (h2 : ∀ p, p ∈ A → p ∈ M → False) : A ⊆ E \ M := by
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨h1 p hp, fun hm => h2 p hp hm⟩

private theorem rk_nrootDisj (a b : String) (h : a ≠ b) :
    ∀ p, p ∈ (↑(nroot.@a) : CoPset) → p ∈ (↑(nroot.@b) : CoPset) → False :=
  fun p h1 h2 => ndot_ne_disjoint nroot h p ⟨h1, h2⟩

/-- The WAL store's namespace is outside the data store's and the member invariant's. -/
theorem walStoreN_sub_dm : (↑walStoreN : CoPset) ⊆ ((⊤ : CoPset) \ ↑dataN) \ ↑memberN :=
  rk_subDiff (rk_subDiff CoPset.subseteq_top (rk_nrootDisj "robustWalStore" "robustData" (by decide)))
    (rk_nrootDisj "robustWalStore" "etcdMemberPhase" (by decide))

/-- **The member's lifecycle half is at the WAL store's phase**: code's half of the store's state `w` at a fresh phase
`k` and the member's `walFresh` half at `k'` give `k' = k` (the store's lifecycle half at `w` is `walFresh` at `k`). -/
theorem compStore_freshAgreeG (a : WalA GF) (γw γk γhw γhw2 γnm γds γwf γbn γpn γwt : GName) (tok : IProp GF)
    [Timeless tok] (w : WalAbs) (k k' : WalFresh) (hk : w.fresh? = some k) (q : Qp) (E : CoPset)
    (hE : (↑walStoreN : CoPset) ⊆ E) :
    ⊢ walStore (L := hG.goose_localGS) walStoreN γw (fun w0 => iprop(walRepR a γk γhw γhw2 γnm γds w0 ∗
          compWalLife γwf γbn γpn γwt w0)) tok -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ ghostVar γw (1 : Qp).half w -∗
      Perennial.EtcdGrove.Robust.walFresh γwf q k' ={E}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ghostVar γw (1 : Qp).half w ∗
        Perennial.EtcdGrove.Robust.walFresh γwf q k' ∗ ⌜k' = k⌝ := by
  iintro #Hws Hnc Hγ Hwf
  iunfold walStore at Hws
  iinv Hws with Hi Hcl
  imod Hi
  icases Hi with (⟨%w0, Hγ0, Hrep, Hlife⟩ | ⟨Hcr, -⟩)
  · icases ghostVar_agree γw _ _ _ _ $$ Hγ Hγ0 with %hw
    subst hw
    iunfold compWalLife at Hlife
    icases Hlife with (Hu | ⟨%md', %hb, -, -⟩)
    · iunfold compWalLifeU at Hu
      icases Hu with ⟨%k0, %hk0, Hwf0, Hun, Hpk⟩
      icases walFresh_agreeK γwf _ _ _ _ $$ Hwf0 Hwf with %he
      have h0 : k0 = k := Option.some.inj (hk0.symm.trans hk)
      subst h0
      imod Hcl $$ [Hγ0 Hrep Hwf0 Hun Hpk] with -
      · inext
        ileft
        iexists w
        iframe Hγ0 Hrep
        iunfold compWalLife
        ileft
        iunfold compWalLifeU
        iexists k0
        iframe Hwf0 Hun Hpk
        ipureintro; exact hk0
      imodintro
      iframe Hnc Hγ Hwf
      ipureintro; exact he.symm
    · exact absurd hb (walAbs_fresh_not_born hk)
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr

/-- **`wal.Create`'s witness out of the member invariant's tie** at the WAL store's phase `k` (`.none`, or `.unsaved`
at `Exist`'s `false`): at `.unsaved`, the named-WAL arm is refuted by code's checked witness at the `Exist` pin
(`walCheckedF_noMark`), the created arm by code's unshot handle; the third arm, and `.none`, hold it. -/
theorem phaseTie_take (Xc : CompExports GF)
    (hBN : Xc.walBootNamed = fun γ => iprop(∃ i : Nat, walNamedMark γ i))
    (hCr : Xc.walCreated = fun γ => iprop(∃ h : WalH GF, walHdlS γ h)) (C : CoupleCtx)
    (KBn KBs : IProp GF) (a : WalA GF) (X : WalAbs → IProp GF) (tok : IProp GF)
    (γw γk γhw γhw2 γnm γds : GName) (s : Bool) (k : WalFresh) (b : DbFresh) (w : WalAbs) (i : Nat) (ic : w64 × w64)
    (hk : w.fresh? = some k) (hnp : ∀ md, k ≠ .pending md) (hic : ic.2 = W64 0) (E : CoPset)
    (hE : (↑walStoreN : CoPset) ⊆ E) :
    phaseTie Xc C KBn KBs γnm γhw s k b ∗
      walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) tok ∗
      walRWF γw γk γhw γhw2 w (some (i, true, ic)) ∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ⊢
    |={E}=> (KBn ∗ (KBn -∗ phaseTie Xc C KBn KBs γnm γhw s k b) ∗
      walRWF γw γk γhw γhw2 w (some (i, true, ic)) ∗ notCrashed (hC := hG.goose_localGS.goose_crashGS)) := by
  iintro ⟨Hti, #Hws, Hw, Hnc⟩
  cases k with
  | none =>
    simp only [phaseTie]
    imodintro
    iframe Hti Hw Hnc
    iintro H; iexact H
  | unsaved md =>
    simp only [phaseTie, hBN, hCr]
    icases Hti with (⟨⟨%j, Hmk⟩, -, -⟩ | ⟨⟨%h, Hhs⟩, -⟩ | ⟨%hpo, HKn⟩)
    · imod walCheckedF_noMark a X tok γw γk γhw γhw2 γnm γds w i ic j E hE hic $$ [Hw Hmk Hnc] with Hf
      · iframe Hws Hw Hmk Hnc
      iexfalso; iexact Hf
    · icases (walRWF_some γw γk γhw γhw2 w i true ic).1 $$ Hw with ⟨-, Hp, -, -, -⟩
      unfold walHdlP walHdlS
      icases dghostVar_agree γhw _ _ _ _ $$ Hp Hhs with %hh
      cases hh
    · imodintro
      iframe HKn Hw Hnc
      iintro HKn
      iright; iright
      iframe HKn
      ipureintro; exact hpo
  | pending md => exact absurd rfl (hnp md)

/-- **The body's `.first` arm, its lifecycle half and its tie lent** (the rest of the arm kept), or the leftover body. -/
theorem dataBodyFirst_life (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs) :
    dataBodyAt (GF := GF) c cl g d .first ⊢
      (∃ b : DbFresh, dataFirstLife cl g d b ∗ (dataFirstLife cl g d b -∗ dataBodyAt c cl g d .first)) ∨
        dataFirstLeft c cl g d := by
  simp only [dataBodyAt]
  iintro (⟨%blank, %jd, %cd, %ms, %n, %Dd, %b, %w, %ht, Hfr, Hl, Hrest⟩ | HL)
  · ileft
    iexists b
    iframe Hl
    iintro Hl
    ileft
    iexists blank, jd, cd, ms, n, Dd, b, w
    iframe Hfr Hl Hrest
    ipureintro; exact ht
  · iright; iexact HL

/-- **The re-key at the lifecycle's rest** (C6 (b2)): with `wal.Create`'s witness, a carried payload `KBc0 D D` at
non-empty data is re-keyed (`DataCl.KBrekey0`, spending code's first payload's input `cl.Rk0`) and the generation's mark
shot; a keyed one stays; at `∅` nothing moves and `cl.Rk0` is given back (P15 Rk0 route, the lead 2026-12-11: the open's
fresh payload spends it). Out: the shot at non-empty data, or `cl.Rk0` at the data reading as `∅`. -/
theorem dataFirstLife_rekey (cl : DataCl GF) (g : DataG) (d : DataAbs) (b : DbFresh) (hp : d.pend = none) :
    dataFirstLife (GF := GF) cl g d b ∗ cl.KBnone ∗ cl.Rk0 ⊢
      |==> (dataFirstLife cl g d b ∗ cl.KBnone ∗
        ((dataUkShot g ∗ ⌜d.db.getD ∅ ≠ ∅⌝) ∨ (⌜d.db.getD ∅ = ∅⌝ ∗ cl.Rk0))) := by
  unfold dataFirstLife dataKBLeftU
  iintro ⟨(⟨%ht, Hk, Ht⟩ | ⟨%D, %hw, -, -⟩), Hn, HR⟩
  rotate_left
  · iexfalso; ipureintro; rw [hw.2.1] at hp; cases hp
  icases Hk with (⟨#Hs, Hkk⟩ | ⟨Hu, Hkl⟩)
  · imodintro
    iframe Hn
    isplitl [Hkk Ht]
    · ileft
      iframe Ht
      isplitr; · ipureintro; exact ht
      ileft
      iframe Hs Hkk
    · by_cases h0 : d.db.getD ∅ = ∅
      · iright; iframe HR; ipureintro; exact h0
      · ileft; iframe Hs; ipureintro; exact h0
  · unfold dataKBLeft
    icases Hkl with (⟨%he, Ho⟩ | ⟨%D, %hd, Hc0⟩)
    · imodintro
      iframe Hn
      isplitl [Hu Ho Ht]
      · ileft
        iframe Ht
        isplitr; · ipureintro; exact ht
        iright
        iframe Hu
        ileft
        iframe Ho
        ipureintro; exact he
      · iright; iframe HR; ipureintro; exact he
    · have hg : d.db.getD ∅ = D := by rw [hd]; rfl
      by_cases h0 : D = ∅
      · imodintro
        iframe Hn
        isplitl [Hu Hc0 Ht]
        · ileft
          iframe Ht
          isplitr; · ipureintro; exact ht
          iright
          iframe Hu
          iright
          iexists D
          iframe Hc0
          ipureintro; exact hd
        · iright; iframe HR; ipureintro; rw [hg]; exact h0
      imod (cl.KBrekey0 D) $$ [Hc0 Hn HR] with ⟨Hc, Hn⟩
      · iframe Hc0 Hn HR
      imod dghostVar_update true g.γuk false $$ Hu with Hu
      imod dghostVar_persist g.γuk 1 true $$ Hu with #Hs
      imodintro
      iframe Hn
      isplitl [Hc Ht]
      · ileft
        iframe Ht
        isplitr; · ipureintro; exact ht
        ileft
        isplitr; · unfold dataUkShot; iexact Hs
        iright
        iexists D
        iframe Hc
        ipureintro; exact hg
      · ileft
        isplitr; · unfold dataUkShot; iexact Hs
        ipureintro; rw [hg]; exact h0

/-- **The re-key at `wal.Exist`'s `false`** (C6 (b2), the instance's `hNoWal`): the data store, code's half of its state
at `d` (nothing pending) and its view at `.first` and row state `x`, the member's fact, the WAL store and code's checked
witness at the `Exist` pin give, under `notCrashed`, the body re-keyed (`dataFirstLife_rekey`) and code's half
of the outcome: the generation's mark shot at non-empty data, or code's first payload's input `cl.Rk0` given back
at the data reading as `∅` (P15 Rk0 route). -/
theorem btfRekeyNoWal (X : WalAbs → IProp GF) (cl : DataCl GF) (dc : DataN) (g : DataG) (γt γnm γhw γds : GName)
    (a : WalA GF) (γw γk γhw2 γtw : GName) (w' : WalAbs) (i : Nat) (ic : w64 × w64)
    (hw' : w' = .none ∨ ∃ md, w' = .made md [] 0) (hic : ic.2 = W64 0) (d : DataAbs) (hp : d.pend = none)
    (J i0 : Fs.Ino) (x : Fs.Ino × DirCl × DataSub × backend.Data) :
    memberInvX X cl dc g γnm γhw γds ∗
      walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w))
        (token γtw) ∗
      walRWF γw γk γhw γhw2 w' (some (i, true, ic)) ∗ isDataStore dc cl g γt ∗ ghostVar g.γa (1 : Qp).half d ∗
      dataView g (.first, J, i0) ∗ ghostVar g.γdr (1 : Qp).half x ∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
      cl.Rk0 ⊢
    |={⊤}=> (notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walRWF γw γk γhw γhw2 w' (some (i, true, ic)) ∗
      ghostVar g.γa (1 : Qp).half d ∗ dataView g (.first, J, i0) ∗ ghostVar g.γdr (1 : Qp).half x ∗
      ((dataUkShot g ∗ ⌜d.db.getD ∅ ≠ ∅⌝) ∨ (⌜d.db.getD ∅ = ∅⌝ ∗ cl.Rk0))) := by
  unfold memberInvX memberInvR
  iintro ⟨⟨%Cm, %id, %γwf, %γt', %γrl, %KBs, %hKB, %hX, #Hmi⟩, #Hws, Hw, #Hds, Ha, Hv, Hdr, Hnc, HR⟩
  obtain ⟨hKBt, -, -⟩ := hKB
  haveI := hKBt
  haveI := cl.hKNt
  subst hX
  obtain ⟨k, hk, hnp⟩ : ∃ k : WalFresh, w'.fresh? = some k ∧ ∀ md, k ≠ .pending md := by
    rcases hw' with rfl | ⟨md, rfl⟩
    · exact ⟨_, rfl, fun _ h => by cases h⟩
    · exact ⟨_, rfl, fun _ h => by cases h⟩
  have hmd : (↑memberN : CoPset) ## (↑dataN : CoPset) := memberN_disj_dataN
  unfold isDataStore
  icases Hds with ⟨#Hinv, -⟩
  iinv Hinv with Hr Hclose
  imod Hr
  icases Hr with (Hr | ⟨Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRep at Hr
  icases Hr with ⟨%d0, Hγ0, %ph, Hb⟩
  icases ghostVar_agree g.γa _ _ _ _ $$ Ha Hγ0 with %hd
  subst hd
  icases dataBody_view dc cl g d ph $$ Hb with ⟨%bv, %hph, Hbv, Hbk⟩
  icases dataView_agree g _ bv $$ Hv Hbv with %hv
  subst hv
  ihave Hb := Hbk $$ Hbv
  simp only at hph
  subst hph
  icases dataBodyFirst_life dc cl g d $$ Hb with (⟨%b, Hl, Hbk⟩ | HL)
  rotate_left
  · iexfalso
    iapply dataFirstLeft_rowC dc cl g d x
    iframe HL Hdr
  icases (walRWF_some γw γk γhw γhw2 w' i true ic).1 $$ Hw with ⟨Hg, Hp, Hp2, %hfr, Hk⟩
  iinv Hmi with Hm Hcm
  icases Hm with (⟨%k', %b1, %s, Hwm, Hdm, Hrest⟩ | ⟨%md2, Hs, -⟩ | ⟨Hcr, -⟩)
  · isimp only [compX] at Hwm Hdm
    imod Hwm
    imod Hdm
    imod compStore_freshAgreeG a γw γk γhw γhw2 γnm γds γwf g.γbn g.γpn g.γwt (token γtw) w' k k' hk _ _
      walStoreN_sub_dm $$ Hws Hnc Hg Hwm with ⟨Hnc, Hg, Hwm, %hkk⟩
    subst hkk
    icases Hrest with ⟨Hph, Hrs, Hti, Hpc0, Hu⟩
    have ht := phaseTie_compX_timeless Cm id dc g γrl cl.C cl.KBnone KBs γnm γhw s k' b1
    haveI := ht
    imod Hti
    ihave Hw := (walRWF_some γw γk γhw γhw2 w' i true ic).2 $$ [Hg Hp Hp2 Hk]
    · iframe Hg Hp Hp2 Hk; ipureintro; exact hfr
    imod phaseTie_take (compX Cm id dc g γrl) rfl rfl cl.C cl.KBnone KBs a (compWalLife γwf g.γbn g.γpn g.γwt) (token γtw)
      γw γk γhw γhw2 γnm γds s k' b1 w' i ic hk hnp hic _ walStoreN_sub_dm $$ [Hti Hw Hnc]
      with ⟨HKn, Hback, Hw, Hnc⟩
    · iframe Hti Hws Hw Hnc
    imod dataFirstLife_rekey cl g d b hp $$ [Hl HKn HR] with ⟨Hl, HKn, Hout⟩
    · iframe Hl HKn HR
    imod Hcm $$ [Hwm Hdm Hph Hrs Hback HKn Hpc0 Hu] with -
    · inext
      ileft
      iexists k', b1, s
      isplitl [Hwm]; · isimp only [compX]; iexact Hwm
      isplitl [Hdm]; · isimp only [compX]; iexact Hdm
      iframe Hph Hrs Hpc0 Hu
      iapply Hback; iexact HKn
    imod Hclose $$ [Hγ0 Hbk Hl] with -
    · inext
      ileft
      iunfold dataRep
      iexists d
      iframe Hγ0
      iexists DataPh.first
      iapply Hbk; iexact Hl
    imodintro
    iframe Hnc Hw Ha Hv Hdr
    icases Hout with (⟨#Hs, %he⟩ | ⟨%he, HR⟩)
    · ileft; isplitr; · iexact Hs
      ipureintro
      cases h : d.db <;> simp only [h, Option.getD] at he ⊢ <;> exact he
    · iright; iframe HR; ipureintro
      cases h : d.db <;> simp only [h, Option.getD] at he ⊢ <;> exact he
  · isimp only [compX] at Hs
    imod Hs
    imod compStore_notBornWG a γw γk γhw γhw2 γnm γds γwf g.γbn g.γpn g.γwt (token γtw) md2 w' k hk _
      walStoreN_sub_dm $$ Hws Hnc Hg Hs with %hF
    exact hF.elim
  · imod Hcr
    iexfalso; iapply notCrashed_crashed $$ Hnc Hcr

end proof

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end

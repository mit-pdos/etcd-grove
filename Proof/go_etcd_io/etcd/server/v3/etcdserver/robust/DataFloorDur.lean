/- Lean-first (no Rocq counterpart).

**`dataFloorDur.law`, proved** (#92 P15 (b) (C), d4-hSC, 2026-12-11): the store's floor raised at a durable commit
(`DataFloorDurLaw.lean`). The sync output from the law's own premises (`bSynced`, the tag, the saved output's name);
code's tie `dataCurO` names the body's open (`γco`'s agreement at `run true`, the phase at `live j true`), whose
`dataLive` refutes its retirement; the floor's free arm raised with code's half of the take token (the revival and live
arms disagree with it); the payload's tie to the floor raised by KBout, in the body at `live j true`, in the open's
commit invariant at `run true` (read from the handle registry with the law's credit). -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataFloorDurLaw
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestartOpen

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode Fs backend

section floorDur
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

private theorem sub_noData {N : Namespace} (h : (↑dataN : CoPset) ## ↑N) :
    (↑N : CoPset) ⊆ (⊤ : CoPset) \ ↑dataN := by
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h q ⟨hn, hq⟩⟩

/-- **The floor's free arm raised to `a`** with code's half of the take token (the revival and live-take arms disagree
with it): the index floor, the removal counter and the ticket ceiling to `max · a`, the floor's lower bound at `a` and
the removal facts below `a`. -/
theorem dataFloorT_raise (c : DataN) (cl : DataCl GF) (g : DataG) (x x0 a : Nat) :
    dataFloorT c cl g x noRec ∗ dataTakeFree g x0 ∗ walBornG g.γbn ⊢
      |==> (dataFloorT c cl g (max x a) noRec ∗ dataTakeFree g (max x0 a) ∗ monoNatLbOwn c.γix a ∗
        □ (∀ j : w64, ⌜uint.nat j < a⌝ -∗ dataRmG c g j)) := by
  unfold dataFloorT
  iintro ⟨⟨Hix, %n, Hrm, %hn, Harm⟩, Htf, #Hbn⟩
  icases Harm with (⟨%x0', Htf', %hx0, Hreg⟩ | ⟨%x0', %j, %Js, %Dj, Hrev, -⟩ | ⟨%x0', %j, %Js, %Dj, Hlv, -⟩)
  rotate_left
  · iunfold dataTakeRev at Hrev; iunfold dataTakeFree at Htf
    icases dghostVar_agree g.γtk _ _ _ _ $$ Htf Hrev with %h
    simp at h
  · iunfold dataTakeLive at Hlv; iunfold dataTakeFree at Htf
    icases dghostVar_agree g.γtk _ _ _ _ $$ Htf Hlv with %h
    simp at h
  iunfold dataTakeFree at Htf Htf'
  icases dghostVar_agree g.γtk _ _ _ _ $$ Htf Htf' with %h
  simp only [Prod.mk.injEq, true_and, and_true] at h
  subst x0'
  imod dghostVar_update_halves ((none, max x0 a, none) : DataTk) g.γtk _ _ $$ Htf Htf' with ⟨Htf, Htf'⟩
  imod mono_nat_own_update (max x a) (Nat.le_max_left x a) $$ Hix with ⟨Hix, #Hixl⟩
  imod mono_nat_own_update (max n a) (Nat.le_max_left n a) $$ Hrm with ⟨Hrm, #Hrml⟩
  ihave Hreg := dataLiveReg_mono g n (max n a) none (Nat.le_max_left n a) $$ Hreg
  ihave #Hixa := monoNatLbOwn_le a (Nat.le_max_right x a) $$ Hixl
  imodintro
  isplitl [Hix Hrm Htf' Hreg]
  · iframe Hix; iexists (max n a); iframe Hrm
    isplitr; · ipureintro; omega
    ileft; iexists (max x0 a); iunfold dataTakeFree; iframe Htf' Hreg; ipureintro; omega
  isplitl [Htf]; · iunfold dataTakeFree; iexact Htf
  iframe Hixa
  iintro !> %j %hj
  iunfold dataRmG
  iframe Hbn
  ileft
  iapply monoNatLbOwn_le (uint.nat j + 1) (by omega) $$ Hrml

/-- **The payload's tie raised to `max x a`** by KBout: the payload `dataKB o cl Dl' Dc'` (current pair), the open's
`dataLive o` and the body's half of `γdt` at `(x, Dl)`, with the sync output `▷ dataOutw o cl.Out D` at `a ≤ idx D`:
the retirement is refuted, KBout gives `idx D ≤ idx Dl', idx Dc'`, and both halves of `γdt` move to `(max x a, Dl)`. -/
theorem dataKB_raise (cl : DataCl GF)
    (hKBout : ∀ Dl Dc D, cl.KBc Dl Dc ∗ cl.Out D ⊢ ⌜cl.idx D ≤ cl.idx Dl ∧ cl.idx D ≤ cl.idx Dc⌝)
    (o : DataO) (Dl' Dc' Dl D : backend.Data) (x a : Nat) (ha : a ≤ cl.idx D) (E : CoPset) :
    dataKB o cl Dl' Dc' ∗ dataLive o ∗ ghostVar o.γdt (1 : Qp).half (x, Dl) ∗ ▷ dataOutw o cl.Out D ⊢
      |={E}=> (dataKB o cl Dl' Dc' ∗ dataLive o ∗ ghostVar o.γdt (1 : Qp).half (max x a, Dl) ∗
        ⌜a ≤ cl.idx Dl' ∧ a ≤ cl.idx Dc'⌝) := by
  haveI := cl.hKBt Dl' Dc'
  have hK : ⊢ cl.KBc Dl' Dc' -∗ cl.Out D -∗ ⌜cl.idx D ≤ cl.idx Dl' ∧ cl.idx D ≤ cl.idx Dc'⌝ := by
    iintro H1 H2; iapply hKBout; iframe H1 H2
  unfold dataKB
  iintro ⟨⟨Hdb, (Hr | ⟨HK, HT⟩)⟩, Hl, Hg, Ho⟩
  · iexfalso; iapply dataLive_retired o; iframe Hl Hr
  ihave Hp : iprop(▷ (dataLive o ∗ cl.KBc Dl' Dc' ∗ ⌜cl.idx D ≤ cl.idx Dl' ∧ cl.idx D ≤ cl.idx Dc'⌝)) $$ [Hl HK Ho]
  · inext
    iunfold dataOutw at Ho
    icases Ho with (Hr | HO)
    · iexfalso; iapply dataLive_retired o; iframe Hl Hr
    icases hK $$ HK HO with %h
    iframe Hl HK; ipureintro; exact h
  imod Hp with ⟨Hl, HK, %h⟩
  unfold dataKBTie
  icases HT with ⟨%w, Hw, %hw⟩
  icases ghostVar_agree o.γdt _ _ _ _ $$ Hg Hw with %he
  subst he
  obtain ⟨h1, h2, h3⟩ := hw
  imod ghostVar_update_halves (max x a, Dl) o.γdt _ _ $$ Hg Hw with ⟨Hg, Hw⟩
  imodintro
  isplitl [Hdb HK Hw]
  · iframe Hdb; iright; iframe HK; iexists (max x a, Dl); iframe Hw; ipureintro
    exact ⟨Nat.max_le.2 ⟨h1, Nat.le_trans ha h.1⟩, Nat.max_le.2 ⟨h2, Nat.le_trans ha h.2⟩, h3⟩
  iframe Hl Hg; ipureintro
  exact ⟨Nat.le_trans ha h.1, Nat.le_trans ha h.2⟩

/-- **The commit invariant's content raised** (`run true`): every live arm of `cmtBodyK` holds the payload, whose tie
`dataKB_raise` raises; the closed arm's `token γo` is the body's (`dataBkOpen`'s), refuted. -/
theorem cmtBodyK_raise (cl : DataCl GF)
    (hKBout : ∀ Dl Dc D, cl.KBc Dl Dc ∗ cl.Out D ⊢ ⌜cl.idx D ≤ cl.idx Dl ∧ cl.idx D ≤ cl.idx Dc⌝)
    (γb : BNames) (P : BParams) (W Pk : IProp GF) (i1 : Ino) (γo : GName) (o : DataO) (Dl D : backend.Data)
    (x a : Nat) (ha : a ≤ cl.idx D) (E : CoPset) :
    ▷ cmtBodyK γb P W Pk i1 (dataKB o cl) γo ∗ token γo ∗ dataLive o ∗ ghostVar o.γdt (1 : Qp).half (x, Dl) ∗
      □ ▷ dataOutw o cl.Out D ⊢
      |={E}=> (▷ cmtBodyK γb P W Pk i1 (dataKB o cl) γo ∗ token γo ∗ dataLive o ∗
        ghostVar o.γdt (1 : Qp).half (max x a, Dl)) := by
  unfold cmtBodyK
  iintro ⟨Hc, Ht, Hl, Hg, #Ho⟩
  icases Hc with (⟨%Dc', %Dl', Hkp, >HKB, Hfk, Hrg, Hrt⟩ | ⟨Hst, (⟨%Dl', %Dn', Hkp, >HKB, Hrt⟩ |
    ⟨%Dn', Hrc, (⟨%Dl', Hfd, >HKB⟩ | >Htk)⟩)⟩)
  · imod dataKB_raise cl hKBout o Dl' Dc' Dl D x a ha E $$ [HKB Hl Hg] with ⟨HKB, Hl, Hg, -⟩
    · iframe HKB Hl Hg Ho
    imodintro
    iframe Ht Hl Hg
    inext; ileft; iexists Dc', Dl'; iframe Hkp HKB Hfk Hrg Hrt
  · imod dataKB_raise cl hKBout o Dl' Dn' Dl D x a ha E $$ [HKB Hl Hg] with ⟨HKB, Hl, Hg, -⟩
    · iframe HKB Hl Hg Ho
    imodintro
    iframe Ht Hl Hg
    inext; iright; iframe Hst; ileft; iexists Dl', Dn'; iframe Hkp HKB Hrt
  · imod dataKB_raise cl hKBout o Dl' Dn' Dl D x a ha E $$ [HKB Hl Hg] with ⟨HKB, Hl, Hg, -⟩
    · iframe HKB Hl Hg Ho
    imodintro
    iframe Ht Hl Hg
    inext; iright; iframe Hst; iright; iexists Dn'; iframe Hrc; ileft; iexists Dl'; iframe Hfd HKB
  · iexfalso; iapply token_exclusive γo $$ Ht Htk

/-- **`dataFloorDur.law`** (#92 P15 (b) (C)). -/
theorem dataFloorDur_holds (cl : DataCl GF) : dataFloorDur.law cl := by
  intro hKBout c g γt ph J i0 o D ai x0 γB gout hai
  iintro Hlc #Hs Hv Hco #Hbn #Hsy #Htag #Hgo #Hsp Htf Hnc
  -- the sync output, at the law's saved output
  iunfold bSynced at Hsy
  icases Hsy with (#Hnone | ⟨%gout', %Out', #Hgo', #Hsp', #HOut⟩)
  · ihave %h := bModeTag_agree γB none (some i0) $$ [$Hnone $Htag]
    cases h
  ihave #Heq := bModeGout_savedPred_agree γB gout gout' (dataOutw o cl.Out) Out' D $$ [$Hgo $Hsp $Hgo' $Hsp']
  ihave #Ho : iprop(□ ▷ dataOutw o cl.Out D) $$ []
  · imodintro; inext; iapply internal_eq_rewrite_wand $$ Heq HOut
  -- the store
  iunfold isDataStore at Hs
  icases Hs with ⟨#Hinv, #HH⟩
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
  icases Hi with >Hi
  icases Hi with (Hrep | ⟨Hc, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hc
  iunfold dataRep at Hrep
  icases Hrep with ⟨%d, Ha, %ph', Hb⟩
  icases dataBody_view c cl g d ph' $$ Hb with ⟨%bv, %hph, Hbv, Hbk⟩
  icases dataView_agree g _ bv $$ Hv Hbv with %hv
  subst hv
  ihave Hb := Hbk $$ Hbv
  simp only at hph
  subst hph
  iunfold dataCurO at Hco
  icases Hco with (⟨%hph, Hco⟩ | %hph)
  · -- `run true`: code's half of `γco` names the open; the payload in its commit invariant
    subst hph
    isimp only [dataBodyAt] at Hb
    icases Hb with ⟨%jd, %J', %i1, %Dl, %Dc, %x, %n, %htie, #Hborn, Hx, Hsp0, Hdn, Hbk0, Hγ, Hsn, Hlv, Hcr⟩
    iunfold dataCoRun at Hcr
    icases Hcr with ⟨Hcr, Hcr2⟩
    iunfold dataCurOwn at Hco
    icases ghostVar_agree g.γco o _ n _ $$ Hco Hcr with %hon
    subst hon
    imod dataFloorT_raise c cl g x x0 (uint.nat ai) $$ [Hx Htf] with ⟨Hx, Htf, #Hixa, #Hrmf⟩
    · iframe Hx Htf Hbn
    isimp only [dataBkRun, ↓reduceIte] at Hbk0
    iunfold dataBkOpen at Hbk0
    icases Hbk0 with ⟨%γo, #Hpin, Htok, Hlc0⟩
    -- the open's commit invariant, read from the handle registry with the law's credit
    iunfold dataH at HH
    icases HH with ⟨-, #Hreg⟩
    imod inv_acc (E := (⊤ : CoPset) \ ↑dataN) (sub_noData dataN_dataHN) $$ Hreg with ⟨Hrb, Hclose2⟩
    imod lc_fupd_elim_later $$ Hlc Hrb with Hrb
    iunfold dataHB at Hrb
    icases Hrb with ⟨Hps, Hpr, Hpk⟩
    ihave ⟨Hreg', #Hbh⟩ := dataReg_lookup g.γpk (bkHandle c cl g) (γo, i1, o) $$ [Hpk Hpin]
    · iframe Hpk Hpin
    imod Hclose2 $$ [Hps Hpr Hreg'] with -
    · inext; iunfold dataHB; iframe Hps Hpr Hreg'
    iunfold bkHandle at Hbh
    icases Hbh with ⟨%γb, %P, %W, %Pk, %IC, %Out, %gic, %gout2, #Hci⟩
    iunfold cmtInvKc at Hci
    icases Hci with ⟨-, -, -, -, -, -, -, #Hcinv⟩
    imod inv_acc (E := (⊤ : CoPset) \ ↑dataN) (sub_noData dataN_cmtN) $$ Hcinv with ⟨Hc, Hclose3⟩
    icases Hc with (Hc | ⟨>Hcd, -⟩)
    rotate_left
    · iexfalso; iapply notCrashed_crashed $$ Hnc Hcd
    imod cmtBodyK_raise cl hKBout γb P W Pk i1 γo o Dl D x (uint.nat ai) hai _ $$ [Hc Htok Hlv Hγ]
      with ⟨Hc, Htok, Hlv, Hγ⟩
    · iframe Hc Htok Hlv Hγ Ho
    imod Hclose3 $$ [Hc] with -
    · inext; ileft; iexact Hc
    imod Hclose $$ [Ha Hx Hsp0 Hdn Hlc0 Htok Hγ Hsn Hlv Hcr Hcr2] with -
    · inext; ileft; iunfold dataRep; iexists d; iframe Ha; iexists (DataPh.run true)
      isimp only [dataBodyAt]
      iexists jd, J', i1, Dl, Dc, (max x (uint.nat ai)), o
      isplitr
      · ipureintro
        exact ⟨htie.1, htie.2.1, (by intro h; cases h), (by intro h; cases h), htie.2.2.2.2⟩
      iframe Hborn Hx Hsp0 Hdn Hγ Hsn Hlv
      isplitl [Hlc0 Htok]
      · simp only [dataBkRun, ↓reduceIte]; iunfold dataBkOpen; iexists γo; iframe Hpin Htok Hlc0
      iunfold dataCoRun; iframe Hcr Hcr2
    imodintro
    iframe Hnc Hv Htf Hrmf
    isplitl [Hco]
    · iunfold dataCurO; ileft; iunfold dataCurOwn; iframe Hco; ipureintro; rfl
    iunfold dbIdxLb; iexact Hixa
  · -- `live j true o`: the payload in the body
    obtain ⟨j, hj⟩ := hph
    subst hj
    isimp only [dataBodyAt] at Hb
    icases Hb with ⟨%jd, %J', %is, %Ds, %x, %htie, #Hborn, Hx, Hsp0, Hdn, Hfs, HKB, Hγ, Hlv, Hsn, Hcw⟩
    imod dataFloorT_raise c cl g x x0 (uint.nat ai) $$ [Hx Htf] with ⟨Hx, Htf, #Hixa, #Hrmf⟩
    · iframe Hx Htf Hbn
    imod dataKB_raise cl hKBout o Ds Ds Ds D x (uint.nat ai) hai _ $$ [HKB Hlv Hγ] with ⟨HKB, Hlv, Hγ, %hb⟩
    · iframe HKB Hlv Hγ Ho
    imod Hclose $$ [Ha Hx Hsp0 Hdn Hfs HKB Hγ Hlv Hsn Hcw] with -
    · inext; ileft; iunfold dataRep; iexists d; iframe Ha; iexists (DataPh.live j true o)
      isimp only [dataBodyAt]
      iexists jd, J', is, Ds, (max x (uint.nat ai))
      isplitr
      · ipureintro
        obtain ⟨h1, h2, h3, h4, h5⟩ := htie
        exact ⟨h1, h2, h3, Nat.max_le.2 ⟨h4, hb.1⟩, h5⟩
      iframe Hborn Hx Hsp0 Hdn Hfs HKB Hγ Hlv Hsn Hcw
    imodintro
    iframe Hnc Hv Htf Hrmf
    isplitr
    · iunfold dataCurO; iright; ipureintro; exact ⟨j, rfl⟩
    iunfold dbIdxLb; iexact Hixa

end floorDur

end Robust
end EtcdGrove
end Perennial

/- Lean-first (no Rocq counterpart).

**The member's snapshot map out of the member invariant, at the snapshot directory's pin** (#92 7607355847, the
snapshot map through `BtFData`'s snapshot step; etcd-grove-d4 hSC helper, 2026-12-10): `compX_takeSnapMap`
(`CompLendFresh.lean`, branch `d4-hsc-lend/2026-12-10`, at `etcdDistGF` and the component's names `n`) ported to
robust-4b's member invariant and stated over any `GF` at the data store's names, the witness the data side's
`BtFData.ok.hSS` (`BootFirstComp.lean`) is proved with: at the step that sets the snapshot directory's pin `g.γps`
(`bootstrapSnapshot`'s return at the data store, route (A): `dataReturnS`, after `TouchDirAll(cfg.SnapDir())` made
`member/snap`), `compX.unborn`'s
`ghostMapAuth γd 1 ∅` comes out and the pin's receipt `dataPin g.γps γk` goes in its place, which keeps the not-born arm
valid (the crash then gives the authority back from the data body, `dataUnbornOut`).

Sound only there: both unset halves `dataPinNone` (the body's and the handles' registry's) refute an earlier take (the
receipt's arm); `dataPin` is persistent and refutes nothing, so at `NewServer`'s `snapDir_init`, after the pin is set, a
second take could not be excluded. Code's half of the WAL store's state at a fresh phase refutes a born member,
`notCrashed` a crashed one.

The map is at the data store's name `dc.γd` (the convention of the data body's crash side, `dataUnbornOut`'s
`ghostMapAuth c.γd 1 ∅`), given that the member's snapshot location is it (`Cm.γ.snapLoc id = some dc.γd`,
`compDiskI`'s `C.γ.snapLoc id = some N.c.γd`): the data side's instance needs that fact beside the member's `Pm`.

Defs tier: definitions and lemmas, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtFCreateUpd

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
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

local instance : Inhabited WalFresh := ⟨.none⟩
local instance : Inhabited DbFresh := ⟨.absent⟩

/-- **The WAL store refutes a born member** at code's half of its state at a fresh phase (`walRWF`'s): the store's
lifecycle half at that state is its not-born arm, whose `walFresh` half refutes `walSaved`. (`CompLendFresh.lean`'s
`compStore_notBornW`, at any `GF` and names.) -/
theorem compStore_notBornWG (a : WalA GF) (γw γk γhw γhw2 γnm γds γwf γbn γpn γwt : GName) (tok : IProp GF) [Timeless tok]
    (md : WalMeta) (w : WalAbs) (k : WalFresh) (hk : w.fresh? = some k) (E : CoPset)
    (hE : (↑walStoreN : CoPset) ⊆ E) :
    ⊢ walStore (L := hG.goose_localGS) walStoreN γw (fun w0 => iprop(walRepR a γk γhw γhw2 γnm γds w0 ∗
          compWalLife γwf γbn γpn γwt w0)) tok -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ ghostVar γw (1 : Qp).half w -∗ walSaved γwf md ={E}=∗
      False := by
  iintro #Hws Hnc Hγ #Hsv
  iunfold walStore at Hws
  imod inv_acc hE $$ Hws with ⟨Hi, -⟩
  imod Hi with Hi
  icases Hi with (⟨%w', Hγ', -, Hlife⟩ | ⟨Hcr, -⟩)
  · icases ghostVar_agree γw _ _ _ _ $$ Hγ Hγ' with %hw
    subst hw
    iunfold compWalLife at Hlife
    icases Hlife with (Hu | ⟨%md', %hb, -, -⟩)
    · iunfold compWalLifeU at Hu
      icases Hu with ⟨%k', -, Hwf, -⟩
      unfold Perennial.EtcdGrove.Robust.walFresh walSaved
      icases dghostVar_agree γwf _ _ _ _ $$ Hwf Hsv with %hh
      cases hh
    · exact absurd hb (walAbs_fresh_not_born hk)
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr

/-- **The snapshot map out of the member invariant** (`compX_takeSnapMap`, at any `GF` and names; see the file
header): at the step that sets the snapshot directory's pin `g.γps` (both unset halves), `compX.unborn`'s
`ghostMapAuth dc.γd 1 ∅` out, the pin set at `γk'` and its receipt in its place. -/
theorem compX_takeSnapMapG (Cm : MemberCl) (id : w64) (dc : DataN) (g : DataG) (γrl : GName) (C : CoupleCtx)
    (KBn KBs : IProp GF) (γwf γt γnm γhw γds : GName) (a : WalA GF) (γw γk γhw2 : GName) (tok : IProp GF) [Timeless tok] (w : WalAbs) (k : WalFresh)
    (hk : w.fresh? = some k) (γk' : GName) (E : CoPset) (hM : (↑memberN : CoPset) ⊆ E)
    (hW : (↑walStoreN : CoPset) ⊆ E \ ↑memberN) (hd : Cm.γ.snapLoc id = some dc.γd) :
    ⊢ memberInvR (compX (GF := GF) Cm id dc g γrl) C KBn KBs γwf dc.γf γt γnm γhw γds -∗
      walStore (L := hG.goose_localGS) walStoreN γw (fun w0 => iprop(walRepR a γk γhw γhw2 γnm γds w0 ∗
          compWalLife γwf g.γbn g.γpn g.γwt w0)) tok -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ ghostVar γw (1 : Qp).half w -∗
      dataPinNone GName g.γps -∗ dataPinNone GName g.γps ={E}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ghostVar γw (1 : Qp).half w ∗ dataPin g.γps γk' ∗
        ghostMapAuth dc.γd 1 (∅ : GMap w64 Unit) := by
  iintro #Hmi #Hws Hnc Hγ Hn1 Hn2
  unfold memberInvR compX
  dsimp only
  imod inv_acc hM $$ Hmi with ⟨Hm, Hclm⟩
  icases Hm with (Hm | Hm | ⟨>Hcr, -⟩)
  · imod later_exists_except0 $$ Hm with ⟨%k', Hm⟩
    imod later_exists_except0 $$ Hm with ⟨%b, Hm⟩
    imod later_exists_except0 $$ Hm with ⟨%s, Hm⟩
    icases Hm with ⟨Hwf, Hdf, Hpo, Hrs, Hti, Hpc, Hr, Hmap⟩
    imod later_exists_except0 $$ Hmap with ⟨%γd, Hmap⟩
    icases Hmap with ⟨>%hd', (>Ha | >Hp)⟩
    · rw [hd] at hd'
      obtain rfl : dc.γd = γd := Option.some.inj hd'
      unfold dataPinNone
      imod dghostVar_update_halves (some γk') g.γps (none : Option GName) (none : Option GName) $$ Hn1 Hn2
        with ⟨Hn1, -⟩
      imod dghostVar_persist g.γps (1 : Qp).half (some γk') $$ Hn1 with #Hp
      imod Hclm $$ [Hwf Hdf Hpo Hrs Hti Hpc Hr] with -
      · inext
        ileft
        iexists k', b, s
        isplitl [Hwf]
        · iexact Hwf
        isplitl [Hdf]
        · iexact Hdf
        isplitl [Hpo]
        · iexact Hpo
        isplitl [Hrs]
        · iexact Hrs
        isplitl [Hti]
        · iexact Hti
        isplitl [Hpc]
        · iexact Hpc
        isplitl [Hr]
        · iexact Hr
        iexists dc.γd
        isplitr
        · ipureintro; exact hd
        iright
        iexists γk'
        unfold dataPin
        iexact Hp
      imodintro
      iframe Hnc Hγ Ha
      unfold dataPin; iexact Hp
    · icases Hp with ⟨%γk'', Hp⟩
      unfold dataPin dataPinNone
      icases dghostVar_agree g.γps _ _ _ _ $$ Hp Hn1 with %hh
      cases hh
  · imod later_exists_except0 $$ Hm with ⟨%md, Hm⟩
    icases Hm with ⟨>#Hsv, -⟩
    imod compStore_notBornWG a γw γk γhw γhw2 γnm γds γwf g.γbn g.γpn g.γwt tok md w k hk _ hW $$ Hws Hnc Hγ Hsv
      with %hF
    exact hF.elim
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr

end proof

end Robust
end etcd_dist
end EtcdGrove
end Perennial

/- Lean-first (no Rocq counterpart).

**A member's generation whose data directory etcd's own `main` reads before the server starts** (p2-su-start, 2026-12-25; I-F). The dist program's
generation slot (`memberGenSlotR`, `NewServerFacade.lean`) holds the member's whole disk at rest until `NewServer`'s step. etcd's `main` reads the data
directory first (`identifyDataDirOrDie`), so it has to own a part of it for a while, and a crash at that time must still find the member's disk.

* `MemberDiskI.DirLend I C Q dd`: the disk at rest lends the directory `dd` (`etcdmain.DataDir.own`) and stays known in a form `Lent` (law `lend`);
  the directory comes back (law `back`); a crash meanwhile leaves the next generation's disk and protocol state (law `crash`, `restCrash.law`'s form).
* `memberGenSlotL`: the generation's slot over it, `memberGenSlotR` with the lent disk in the place of the whole one.
* `memberGenL_start`: at the start of a generation, `memberGenR` gives the slot, its two tokens and the directory for `main`.
* `memberGenL_boot`: at a step of `StartEtcd`, the directory given back, the member's boot runs (law (2)) and the slot is at its booted arm.
* `memberGenL_crash`: a crash at any time leaves the next generation's `memberGenR`.

Defs tier: definitions and lemmas over the interface's laws. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.NewServerFacade
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.DataDir

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur)

section lend

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

/-- **The member's disk at rest lends its data directory `dd`** (see the file header). `Win` says what is lent; `side` is what the borrower holds
beside the directory itself. -/
structure MemberDiskI.DirLend (I : MemberDiskI etcdDistGF) (C : MemberCl) (Q : Fs.OsState → Fs.OsState → Prop) (dd : GoString) where
  Win : Type
  /-- The disk at rest while the directory is lent. -/
  Lent : Win → GName → GooseLocalGS etcdDistGF → MemberDur → IProp etcdDistGF
  side : GooseLocalGS etcdDistGF → Win → Qp → etcdmain.DataDir → IProp etcdDistGF
  lend : ∀ (L : GooseLocalGS etcdDistGF) (γm : GName) (ds : MemberDur),
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    I.disk γm (atCtx L) ds ⊢ ∃ (R : Fs.Roots) (qc : Qp) (D : etcdmain.DataDir) (x : Win),
      ⌜D.hasProxy = false⌝ ∗ Fs.osInv ∗ Fs.osSharedInv R ∗ D.own R dd qc ∗ side (atCtx L) x qc D ∗ Lent x γm (atCtx L) ds
  back : ∀ (L : GooseLocalGS etcdDistGF) (γm : GName) (ds : MemberDur) (R : Fs.Roots) (qc : Qp) (D : etcdmain.DataDir) (x : Win),
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    Fs.osSharedInv R ∗ D.own R dd qc ∗ side (atCtx L) x qc D ∗ Lent x γm (atCtx L) ds ⊢
      |={⊤ \ ↑memberRobustN}=> I.disk γm (atCtx L) ds
  crash : ∀ (L L' : GooseLocalGS etcdDistGF) (V' : Fs.Hist) (γm : GName) (ds : MemberDur) (x : Win),
    L.goose_go_local_context = lctx → L'.goose_go_local_context = lctx →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
    (⊢ etcdstart.clusterFacts C.γ C.γk C.issued C.cnt C.wn C.fs C.gen -∗
      Lent x γm (atCtx L) ds -∗ I.proto γm (atCtx L) ds -∗
      crashed (hC := L.goose_crashGS) -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗
      Fs.osInv (L := L') ={⊤}=∗
      ∃ (γm' : GName) (ds' : MemberDur), I.disk γm' L' ds' ∗ I.proto γm' L' ds')

variable {I : MemberDiskI etcdDistGF} {C : MemberCl} {Q : Fs.OsState → Fs.OsState → Prop} {dd : GoString}

/-- **The generation slot while `main` may hold the data directory**: the member's disk, the directory lent at `x`, with its protocol state; or booted,
with the run's keep; or taken by the crash handler (`memberGenSlotR`'s last two arms). -/
def memberGenSlotL (l : MemberDiskI.DirLend I C Q dd) (γh γb : GName) (L : GooseLocalGS etcdDistGF) (x : l.Win) (γm : GName) (ds : MemberDur) :
    IProp etcdDistGF :=
  letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L⟩
  inv memberRobustN iprop((l.Lent x γm (atCtx L) ds ∗ I.proto γm (atCtx L) ds) ∨
    (£ crashCredits ∗ token (GF := etcdDistGF) γb ∗ ∃ γm : GName, I.keep γm L) ∨
    (crashed (hC := L.goose_crashGS) ∗ token (GF := etcdDistGF) γh))

instance memberGenSlotL_persistent (l : MemberDiskI.DirLend I C Q dd) (γh γb : GName) (L : GooseLocalGS etcdDistGF) (x : l.Win) (γm : GName)
    (ds : MemberDur) : Persistent (memberGenSlotL l γh γb L x γm ds) := by
  unfold memberGenSlotL; infer_instance

/-- **What `main` holds of the member from its start to `StartEtcd`'s first read**: the slot, the run's token and what goes back with the directory. -/
def memberLentRun (l : MemberDiskI.DirLend I C Q dd) (L : GooseLocalGS etcdDistGF) (qc : Qp) (D : etcdmain.DataDir) (γb γm : GName) (ds : MemberDur) :
    IProp etcdDistGF :=
  letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(∃ (γh : GName) (x : l.Win), memberGenSlotL l γh γb L x γm ds ∗ token (GF := etcdDistGF) γb ∗ l.side (atCtx L) x qc D)

/-- **The start of a generation** (see the file header): `main` gets the data directory, in the form `startEtcdOrProxyV2` takes it. -/
theorem memberGenL_start (l : MemberDiskI.DirLend I C Q dd) (L : GooseLocalGS etcdDistGF) :
    letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L⟩
    memberGenR I C L ⊢ |={⊤}=> etcdstart.clusterFacts C.γ C.γk C.issued C.cnt C.wn C.fs C.gen ∗
      ∃ (γh γb γm : GName) (ds : MemberDur) (x : l.Win) (R : Fs.Roots) (qc : Qp) (D : etcdmain.DataDir),
        ⌜D.hasProxy = false⌝ ∗ Fs.osInv ∗ Fs.osSharedInv R ∗ D.own R dd qc ∗ memberLentRun l L qc D γb γm ds ∗
        memberGenSlotL l γh γb L x γm ds ∗ token (GF := etcdDistGF) γh := by
  letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro H
  iunfold memberGenR at H
  icases H with ⟨#Hcf, %γm, %ds, Hd, Hp⟩
  icases l.lend L γm ds $$ Hd with ⟨%R, %qc, %D, %x, %hD, #Hos, #Hsi, HD, Hside, Hl⟩
  imod token_alloc (GF := etcdDistGF) with ⟨%γh, Htkh⟩
  imod token_alloc (GF := etcdDistGF) with ⟨%γb, Htkb⟩
  imod inv_alloc memberRobustN ⊤ (iprop((l.Lent x γm (atCtx L) ds ∗ I.proto γm (atCtx L) ds) ∨
    (£ crashCredits ∗ token (GF := etcdDistGF) γb ∗ ∃ γm : GName, I.keep γm L) ∨
    (crashed (hC := L.goose_crashGS) ∗ token (GF := etcdDistGF) γh))) $$ [Hl Hp] with #Hslot
  · inext; ileft; iframe Hl Hp
  imodintro
  iframe Hcf
  iexists γh, γb, γm, ds, x, R, qc, D
  iframe Hos Hsi HD Htkh
  isplitr
  · ipureintro; exact hD
  isplitl [Hside Htkb]
  · iunfold memberLentRun
    iexists γh, x
    iframe Hside Htkb
    iunfold memberGenSlotL; iexact Hslot
  iunfold memberGenSlotL; iexact Hslot

/-- `memberGenL_start` at any mask (mainarm, 2026-12-28): its update only allocates, so a caller may run it inside an open invariant
(the member's generation slot of theorem A, at the call of `server.EtcdMain`). -/
theorem memberGenL_startE (l : MemberDiskI.DirLend I C Q dd) (L : GooseLocalGS etcdDistGF) (E : CoPset) :
    letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L⟩
    memberGenR I C L ⊢ |={E}=> etcdstart.clusterFacts C.γ C.γk C.issued C.cnt C.wn C.fs C.gen ∗
      ∃ (γh γb γm : GName) (ds : MemberDur) (x : l.Win) (R : Fs.Roots) (qc : Qp) (D : etcdmain.DataDir),
        ⌜D.hasProxy = false⌝ ∗ Fs.osInv ∗ Fs.osSharedInv R ∗ D.own R dd qc ∗ memberLentRun l L qc D γb γm ds ∗
        memberGenSlotL l γh γb L x γm ds ∗ token (GF := etcdDistGF) γh := by
  letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro H
  iunfold memberGenR at H
  icases H with ⟨#Hcf, %γm, %ds, Hd, Hp⟩
  icases l.lend L γm ds $$ Hd with ⟨%R, %qc, %D, %x, %hD, #Hos, #Hsi, HD, Hside, Hl⟩
  imod token_alloc (GF := etcdDistGF) with ⟨%γh, Htkh⟩
  imod token_alloc (GF := etcdDistGF) with ⟨%γb, Htkb⟩
  imod inv_alloc memberRobustN E (iprop((l.Lent x γm (atCtx L) ds ∗ I.proto γm (atCtx L) ds) ∨
    (£ crashCredits ∗ token (GF := etcdDistGF) γb ∗ ∃ γm : GName, I.keep γm L) ∨
    (crashed (hC := L.goose_crashGS) ∗ token (GF := etcdDistGF) γh))) $$ [Hl Hp] with #Hslot
  · inext; ileft; iframe Hl Hp
  imodintro
  iframe Hcf
  iexists γh, γb, γm, ds, x, R, qc, D
  iframe Hos Hsi HD Htkh
  isplitr
  · ipureintro; exact hD
  isplitl [Hside Htkb]
  · iunfold memberLentRun
    iexists γh, x
    iframe Hside Htkb
    iunfold memberGenSlotL; iexact Hslot
  iunfold memberGenSlotL; iexact Hslot

/-- **The member's boot, the directory given back** (see the file header), at a program step (`notCrashed`): ten later credits, as the dist program's
step (`crashCredits_supply`). -/
theorem memberGenL_boot (l : MemberDiskI.DirLend I C Q dd) (id : w64) (hboot : MemberDiskI.boot.law I C id)
    (L : GooseLocalGS etcdDistGF) (hL : L.goose_go_local_context = lctx) (R : Fs.Roots) (qc : Qp) (D : etcdmain.DataDir) (γb γm : GName) (ds : MemberDur) :
    letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L⟩
    isPkgInit (PROP := IProp etcdDistGF) pkg_id.google_golang_org.protobuf.proto ∗
      etcdstart.clusterFacts C.γ C.γk C.issued C.cnt C.wn C.fs C.gen ∗ nodeBootG C.γ.cl srvClusterN C.ps C.ctxs id C.bl ∗
      Fs.osSharedInv R ∗ D.own R dd qc ∗ memberLentRun l L qc D γb γm ds ∗ £ 10 ∗ notCrashed (hC := L.goose_crashGS) ⊢
    |={⊤}=> notCrashed (hC := L.goose_crashGS) ∗ I.code γm L ds := by
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst hL
  letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, ⟨fl, lc, nh, gs, th, cr⟩⟩
  iintro ⟨#Hpp, #Hcf, #Hnb, #Hsi, HD, Hrun, Hlc, Hnc⟩
  iunfold memberLentRun at Hrun
  icases Hrun with ⟨%γh, %x, #Hslot, Htkb, Hside⟩
  iunfold memberGenSlotL at Hslot
  iinv Hslot with Hs Hclose
  all_goals try exact (show (↑memberRobustN : CoPset) ⊆ ⊤ from fun _ _ => CoPset.mem_full)
  icases Hs with (Hg | ⟨-, Htkb2, -⟩ | ⟨Hcr, -⟩)
  · icases (lc_split (n := 9) (m := 1)).1 $$ Hlc with ⟨Hlc5, Hl1⟩
    imod lc_fupd_elim_later (E := ⊤ \ ↑memberRobustN) $$ Hl1 Hg with ⟨Hl, Hp⟩
    imod l.back ⟨fl, lc, nh, gs, th, cr⟩ γm ds R qc D x $$ [HD Hside Hl] with Hd
    · iframe Hsi HD Hside; iexact Hl
    icases (lc_split (n := 4) (m := 5)).1 $$ Hlc5 with ⟨Hlc4, Hl5⟩
    imod (hboot ⟨fl, lc, nh, gs, th, cr⟩ γm ds) $$ Hpp Hcf Hnb Hd Hp Hlc4 Hnc with ⟨Hnc, Hcode, Hkeep⟩
    imod Hclose $$ [Hl5 Htkb Hkeep] with -
    · inext; iright; ileft
      iframe Hl5 Htkb
      iexists γm
      iexact Hkeep
    imodintro
    iframe Hnc Hcode
  · imod Htkb2 with Htkb2
    iexfalso
    iapply token_exclusive (GF := etcdDistGF) γb $$ Htkb Htkb2
  · imod Hcr with Hcr
    iexfalso
    iapply notCrashed_crashed (GF := etcdDistGF) $$ Hnc Hcr

/-- **A crash at any time** (see the file header): while `main` holds the directory (`DirLend.crash`), or after the boot (law (3)). -/
theorem memberGenL_crash (l : MemberDiskI.DirLend I C Q dd) (hcrash : MemberDiskI.crash.law I Q)
    (L L' : GooseLocalGS etcdDistGF) (V' : Fs.Hist) (hL : L.goose_go_local_context = lctx) (hL' : L'.goose_go_local_context = lctx)
    (γh γb γm : GName) (x : l.Win) (ds : MemberDur) :
    letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, L⟩
    (⊢ etcdstart.clusterFacts C.γ C.γk C.issued C.cnt C.wn C.fs C.gen -∗ memberGenSlotL l γh γb L x γm ds -∗ token (GF := etcdDistGF) γh -∗ £ 1 -∗
      crashed (hC := L.goose_crashGS) -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗ Fs.osInv (L := L') ={⊤}=∗ memberGenR I C L') := by
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  obtain ⟨fl', lc', nh', gs', th', cr'⟩ := L'
  simp only at hL hL'
  subst hL
  subst hL'
  letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, ⟨fl, lc', nh, gs, th, cr⟩⟩
  iintro #Hcf #Hslot Htkh Hlc #Hcr Hrest Hic Hosi
  iunfold memberGenSlotL at Hslot
  iinv Hslot with Hs Hclose
  all_goals try exact (show (↑memberRobustN : CoPset) ⊆ ⊤ from fun _ _ => CoPset.mem_full)
  icases Hs with (Hg | ⟨Hl1, -, Hb⟩ | Htk2)
  · imod lc_fupd_elim_later (E := ⊤ \ ↑memberRobustN) $$ Hlc Hg with ⟨Hl, Hp⟩
    imod Hclose $$ [Htkh] with -
    · inext; iright; iright; iframe Hcr Htkh
    imod l.crash ⟨fl, lc', nh, gs, th, cr⟩ ⟨fl', lc', nh', gs', th', cr'⟩ V' γm ds x rfl rfl $$
      Hcf Hl Hp Hcr Hrest Hic Hosi with ⟨%γm', %ds', Hd', Hp'⟩
    imodintro
    iunfold memberGenR
    isplitr
    · iexact Hcf
    iexists γm', ds'
    isplitl [Hd']
    · iexact Hd'
    iexact Hp'
  · imod Hl1 with Hl1
    icases (lc_split (n := 1) (m := 4)).1 $$ Hl1 with ⟨Hl1, Hl4⟩
    imod lc_fupd_elim_later (E := ⊤ \ ↑memberRobustN) $$ Hl1 Hb with Hb
    icases Hb with ⟨%γm1, Hk⟩
    imod Hclose $$ [Htkh] with -
    · inext; iright; iright; iframe Hcr Htkh
    ihave Hlc : £ crashCredits $$ [Hlc Hl4]
    · iapply (lc_split (n := 1) (m := 4)).2; iframe
    imod (hcrash ⟨fl, lc', nh, gs, th, cr⟩ ⟨fl', lc', nh', gs', th', cr'⟩ V' γm1 rfl rfl) $$
      Hk Hlc Hcr Hrest Hic Hosi with ⟨%γm', %ds', Hd', Hp'⟩
    imodintro
    iunfold memberGenR
    isplitr
    · iexact Hcf
    iexists γm', ds'
    isplitl [Hd']
    · iexact Hd'
    iexact Hp'
  · icases Htk2 with ⟨-, Htk2⟩
    imod Htk2 with Htk2
    iexfalso
    iapply token_exclusive (GF := etcdDistGF) γh $$ Htkh Htk2

end lend

end Robust
end etcd_dist
end EtcdGrove
end Perennial

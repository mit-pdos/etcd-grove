/-
**The crash deployment's start** (hraft_robust R7; notes/dsv-hraft.md, "hraft_robust"): the no-crash
deployment's start (`hraft_start`, `Start.lean`, its shares unchanged) over the net and file extensions
(`kvraftExts`), and the conversions of its shares to each machine's heap. As `StartAt.lean` for
`netExts`: the start runs at a heap of its own, `atStartFs lctx G` (`G` with some local ghost names,
`anyLocalFs`, over `[netExt, fsExt]`), and each machine takes its share at its own heap over the same
`G` (`*_atFs`, by unfolding).
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.Start
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.Machines
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.counter.Shared

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net NetFs

namespace github_com.hashicorp.raft.examples.hraftnet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote

attribute [local instance] kvraftExts kvraftExtsSemantics kvraftExtsInterp kvraftExts_hasNet
  kvraftExts_hasFs GooseGlobalGS.gooseInvGS kvraftExts_hasClock

section startAt
variable [go_gctx : GoGlobalContext] {GF : BundledGFunctors} [hPre : GooseGpreS GF]

/-- Some local ghost state over `G` for `[netExt, fsExt]` (its names arbitrary; its Go context
`lctx`): the start's heap's. -/
@[reducible] def anyLocalFs (lctx : GoLocalContext) (G : GooseGlobalGS .hasLC GF) : GooseLocalGS GF :=
  ⟨((⟨G.gooseAllG, default, default⟩ : NetLocalGS GF),
      ((⟨G.gooseAllG, default, default, default, default, default, default, default, default, default,
        default, default, default, default, default, default, default, default, fun _ => go!"", []⟩ : Fs.OsGS GF), ((), (⟨G.gooseAllG, default, default, default⟩ : ClockGS GF), ⟨⟩))), lctx,
    ⟨hPre.goose_preG_heap.na_heap_preG_inG, default⟩,
    goStateGSUpdatePre GF hPre.goose_preG_go_state G.gooseAllG default default,
    ⟨default, 2, by decide⟩, ⟨default⟩⟩

/-- The start's heap: `G` and `anyLocalFs lctx G`. -/
@[reducible] def atStartFs (lctx : GoLocalContext) (G : GooseGlobalGS .hasLC GF) :
    HeapGS .hasLC GF :=
  ⟨G, anyLocalFs lctx G⟩

variable [lctx : GoLocalContext] [sem : go.Semantics] [π : NetProtoGS]
variable [package_sem : github_com.hashicorp.raft.Assumptions]
variable (G : GooseGlobalGS .hasLC GF) (Lexts : Exts.LocalGS _ GooseInterp.interps GF)
  (Lheap : NaHeapGS Loc val GF) (Lgs : GoStateGS GF) (Lthr : ThreadGS GF) (Lcr : CrashGS GF)

theorem srvShare_atFs (K : HCluster GF) (j : Nat) :
    srvShare (hG := atStartFs lctx G) K j ⊢
      srvShare (hG := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩) K j := by
  with_unfolding_all exact .rfl

theorem cliShare_atFs [ρ : RemoteGS] (K : HCluster GF) (c : Nat) :
    cliShare (hG := atStartFs lctx G) K c ⊢
      cliShare (hG := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩) K c := by
  with_unfolding_all exact .rfl

theorem drawInv_atFs (K : HCluster GF) :
    drawInv (hG := atStartFs lctx G) K ⊢ drawInv (hG := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩) K := by
  with_unfolding_all exact .rfl

theorem drawPre_atFs (K : HCluster GF) :
    drawPre (hG := atStartFs lctx G) K ⊢ drawPre (hG := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩) K := by
  with_unfolding_all exact .rfl

theorem clusterSS_atFs (K : HCluster GF) :
    clusterSS (hG := atStartFs lctx G) K → clusterSS (hG := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩) K := by
  with_unfolding_all exact id

theorem drawTok_atFs (K : HCluster GF) : drawTok (hG := atStartFs lctx G) K ⊢ drawTok (hG := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩) K := by
  with_unfolding_all exact .rfl

/-- Remote's pending library reads its model spec `S` only through its model `S.M` (`regS`'s
representation predicate, a heap's, differs between the heaps; its model does not). -/
theorem regS_M_atFs : (regS (hG := atStartFs lctx G)).M = (regS (hG := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩)).M := rfl

omit [lctx : GoLocalContext] [sem : go.Semantics] [package_sem : github_com.hashicorp.raft.Assumptions] in
/-- `pendCtx` at a constant family reads its model spec only through its model. -/
theorem pendCtx_const_congrFs {St J I O : Type} [DecidableEq J] [Pos.Countable I] [Pos.Countable J]
    [Pos.Countable O] (R : RBase GF St J I O) {S1 S2 : github_com.anishathalye.porcupine.ModelSpec GF (linkv.PSet St J)} (h : S1.M = S2.M)
    (γp : PendNames) :
    pendCtx (Gg := G) R (lintest.LinFam.const S1) γp ⊢ pendCtx (Gg := G) R (lintest.LinFam.const S2) γp := by
  unfold pendCtx pendBody
  dsimp only [lintest.LinFam.const]
  rw [h]

omit [lctx : GoLocalContext] [sem : go.Semantics] [package_sem : github_com.hashicorp.raft.Assumptions] in
/-- `pendLib` at a constant family reads its model spec only through its model. -/
theorem pendLib_const_congrFs {St J : Type} {S1 S2 : github_com.anishathalye.porcupine.ModelSpec GF (linkv.PSet St J)} (h : S1.M = S2.M)
    (γp : PendNames) :
    pendLib (Gg := G) (lintest.LinFam.const S1) γp S1.M.init ⊢
      pendLib (Gg := G) (lintest.LinFam.const S2) γp S2.M.init := by
  unfold pendLib
  dsimp only [lintest.LinFam.const]
  rw [h]

theorem pendCtx_atFs (st : GName) (γp : PendNames) :
    pendCtx (Gg := G) (regR (Gg := G) st) (regS (hG := atStartFs lctx G)) γp ⊢
      pendCtx (Gg := G) (regR (Gg := G) st) (regS (hG := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩)) γp := by
  exact pendCtx_const_congrFs G _ (regS_M_atFs G Lexts Lheap Lgs Lthr Lcr) γp

theorem pendLib_atFs (γp : PendNames) :
    pendLib (Gg := G) (regS (hG := atStartFs lctx G)) γp (regS (hG := atStartFs lctx G)).M.init ⊢
      pendLib (Gg := G) (regS (hG := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩)) γp (regS (hG := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩)).M.init := by
  exact pendLib_const_congrFs G (regS_M_atFs G Lexts Lheap Lgs Lthr Lcr) γp

theorem orchShare_atFs [ρ : RemoteGS] (K : HCluster GF) (γp : PendNames) :
    orchShare (hG := atStartFs lctx G) K γp ⊢
      orchShare (hG := ⟨G, ⟨Lexts, lctx, Lheap, Lgs, Lthr, Lcr⟩⟩) K γp := by
  iintro H
  unfold orchShare
  icases H with ⟨#Hcp, #Hra, %Hss, #Hdi, Htok, Hpre, #Hrem, #Hmap, #Hpend, Hlib, Hbud⟩
  ihave #Hdi' := drawInv_atFs G Lexts Lheap Lgs Lthr Lcr K $$ Hdi
  ihave Hpre' := drawPre_atFs G Lexts Lheap Lgs Lthr Lcr K $$ Hpre
  ihave Htok' := drawTok_atFs G Lexts Lheap Lgs Lthr Lcr K $$ Htok
  ihave #Hpend' := pendCtx_atFs G Lexts Lheap Lgs Lthr Lcr K.g.st γp $$ Hpend
  ihave Hlib' := pendLib_atFs G Lexts Lheap Lgs Lthr Lcr γp $$ Hlib
  isplitr; · iexact Hcp
  isplitr; · iexact Hra
  isplitr; · ipureintro; exact ⟨clusterSS_atFs G Lexts Lheap Lgs Lthr Lcr K Hss.1, Hss.2⟩
  isplitr; · iexact Hdi'
  isplitl [Htok']; · iexact Htok'
  isplitl [Hpre']; · iexact Hpre'
  isplitr; · iexact Hrem
  isplitr; · iexact Hmap
  isplitr; · iexact Hpend'
  isplitl [Hlib']; · iexact Hlib'
  iexact Hbud

end startAt

end github_com.hashicorp.raft.examples.hraftnet
end Perennial

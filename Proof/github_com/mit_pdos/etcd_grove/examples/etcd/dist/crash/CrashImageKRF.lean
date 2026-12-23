/- Lean-first (no Rocq counterpart).
# B4-R item 5: the slot's `.restart false o` contents across a crash (2026-12-05, statement only)

`srvKeepRF_crash.law` states what the crash-side of B4-R (`memberFirstCrashR.law`'s restart arm, once `srvKeepAt`'s
`.restart false o` arm is `srvKeepRF`, with R4) needs of the slot's contents: at a crash of the generation `L`, the
contents `srvKeepRF` with the crash law's credit, `crashed`, the crash rest, the id issuer's crash start and the new
generation's `osInv` give the next start's image in keep form (`srvCrashImageK`) at `L'`, with the restart's facts at
a fresh storage registry, at a writer `ρo` the slot's key holds of. The route (`notes/etcd-crash-b4r.md`, START HERE):
the WAL row's crash (the WAL files at `Hs` back exactly: gap 3, waiting on #50's decision on `pur`), the tree's split
(`treeSplitKW`), the backend row's phases (`bkRowNext.law`), the snapshot directory (`snapDir_crash_law_holds`), raft's
vacancy (`nodeCrash`), the image rows from the payload `srvKBW` at the data the crash leaves (`bkImgAny`), and
`snapRowB2` from `walSnapDur`.
-/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.TreeSplitK

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial
namespace EtcdGrove
namespace crashK
open Iris Iris.BI Fs backend bkImage go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section law
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [Hi : HasExt idIssueExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The slot's `.restart false o` contents across a crash** (B4-R item 5; statement, to be proved): at a crash of
`L` into `L'` (the crash premise `Q` giving W1, `hQ`, and bbolt's, `hA1`), `srvKeepRF` (the slot's contents at the
raft names `γ`, member `id`, data directory `dd`, raft state `Sr`, key `kr`, backend opened or not `o`), the crash
law's later credit, `crashed`, the crash rest with nothing taken yet, the id issuer's crash start and the new
generation's `osInv` give, at `L'`: a writer `ρo` the key holds of (`srvKeyAt kr (.restart false o) ρo γm Dn`), the
raft names `γ'` at a fresh storage registry, and the request names `ρ` (`ρo` with raft's at `γ'`), with the restart's
facts at `(γ', ρ)` and the image in keep form (`srvCrashImageK γ' ρ id dd`). `memberRestartK`'s content, but
`kvCongr`, which the caller takes from `memberKrOk` at `kr`. -/
def srvKeepRF_crash.law (Q : OsState → OsState → Prop) : Prop :=
  (∀ st st', Q st st' → WalFs.W1 walCodec st st') → (∀ st st', Q st st' → bbolt.BoltCrashDb st st') →
  ∀ (L L' : GooseLocalGS GF) (V' : Hist) (γ : SrvRaft) (id : w64) (dd : GoString) (Sr : RaftState)
    (kr : SrvKeepKey GF) (γp : GName) (B : SrvRowsB GF) (o : Bool),
    L.goose_go_local_context = lctx → L'.goose_go_local_context = lctx →
    (⊢ srvKeepRF (hG := ⟨G, etcd_dist.atCtx L⟩) γ id dd Sr kr γp B o -∗ £ 1 -∗
      crashed (hC := (etcd_dist.atCtx L).goose_crashGS) -∗
      crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := etcd_dist.atCtx L)) (gooseIdIssueGS (L := etcd_dist.atCtx L')) -∗
      osInv (L := etcd_dist.atCtx L') ={⊤}=∗
      ∃ (ρo : ReqNames) (γm : GName) (Dn : Data) (r : GName),
        ⌜srvKeyAt kr (.restart false o) ρo γm Dn⌝ ∗
        etcdstart.memberRestartFacts (hG := ⟨G, etcd_dist.atCtx L'⟩) { γ with reg := r }
          { ρo with rd := { ρo.rd with raft := ⟨{ γ with reg := r }, [], W64 0⟩ } } id ∗
        srvCrashImageK (hG := ⟨G, etcd_dist.atCtx L'⟩) { γ with reg := r }
          { ρo with rd := { ρo.rd with raft := ⟨{ γ with reg := r }, [], W64 0⟩ } } id dd)

/-- **The snapshot row at the new generation from the WAL's snapshot hook** (step 7; `memberBackend_phase2`'s
argument, on `srvKeepRF`'s rows): the WAL's snapshot durable at the hook `srvSnapSd γd γf` (saved, or at most the
floor), the floor's authority `f ≤ i` and the counter's bound `c ≤ i + 1` give `snapRowB2` (never its `fileAt`
case: `c ≤ σ.b` there). -/
theorem snapRowB2_ofK (L L' : GooseLocalGS GF) (γ : SrvRaft) (dd : GoString) (σ : StorContents) (i : w64)
    (γd γf : GName) (c f : Nat) (hc : c ≤ uint.nat i + 1) (hf : f ≤ uint.nat i) (hrf : walReadFacts σ) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩;
    ⊢ walSnapDur (srvSnapSd γd γf) σ -∗
      monoNatAuthOwn (GF := GF) γf 1 f -∗
      snapRowB2 (hG := ⟨G, etcd_dist.atCtx L'⟩) γ dd σ i γd c := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iintro #Hsd Hfa
  iunfold snapRowB2
  rcases hrf.2.2.2.2 with ⟨-, hb0⟩ | ⟨ms, hsn, hb⟩
  · ileft; ipureintro
    have : σ.b = 0 := by simp [StorContents.b, hb0]
    omega
  · have hbm : σ.b = uint.nat ms.Index' := by simp [StorContents.b, hb]
    iunfold walSnapDur at Hsd
    icases Hsd with (%hn | ⟨%m', %hm', #Hj⟩)
    · rw [hsn] at hn; cases hn
    rw [hsn] at hm'
    cases hm'
    iunfold srvSnapSd at Hj
    icases Hj with (⟨-, #Hsv⟩ | #Hlbf)
    · by_cases hbi : σ.b ≤ uint.nat i
      · ileft; ipureintro; omega
      · iright
        iexists ms.Index'
        isplitr; · ipureintro; omega
        isplitr
        · iapply (show snapSaved (hG := ⟨G, etcd_dist.atCtx L⟩) γd ms.Index' ⊢
            snapSaved (hG := ⟨G, etcd_dist.atCtx L'⟩) γd ms.Index' from .rfl)
          iexact Hsv
        ileft; ipureintro; omega
    · ihave %hle := monoNatLbOwn_valid γf 1 f (uint.nat ms.Index') $$ Hfa Hlbf
      have hle := hle.2
      ileft; ipureintro; omega

/-- **The restart's facts at the new generation, at a fresh storage registry** (step 8; as `MemberBoot`'s restart
arm): the old generation's facts (`srvKeepRF`'s) give raft's names at the start (`ρo.rd.raft = ⟨γ, [], 0⟩`, `c0 = 0`)
and the cluster, and, with the id issuer's crash start (consumed: `idPfxInv_crash`), the facts at `L'` at a fresh
registry `r`, whose empty authority is allocated here. -/
theorem restartFactsK (L L' : GooseLocalGS GF) (γ : SrvRaft) (ρo : ReqNames) (id : w64) :
    ⊢ etcdstart.memberRestartFacts (hG := ⟨G, etcd_dist.atCtx L⟩) γ ρo id -∗
      idIssueCrashStart (gooseIdIssueGS (L := etcd_dist.atCtx L)) (gooseIdIssueGS (L := etcd_dist.atCtx L')) ={⊤}=∗
      ∃ r : GName, ⌜ρo.rd.raft = ⟨γ, [], W64 0⟩ ∧ ρo.rd.kv.c0 = W64 0⌝ ∗
        isCluster (GF := GF) γ.cl srvClusterN ∗
        etcdstart.memberRestartFacts (hG := ⟨G, etcd_dist.atCtx L'⟩) { γ with reg := r }
          { ρo with rd := { ρo.rd with raft := ⟨{ γ with reg := r }, [], W64 0⟩ } } id ∗
        ghostMapAuth (GF := GF) r 1 (∅ : GMap Loc MemStorNamesRec) := by
  iintro #Hrf Hic
  ihave ⟨%hρ, #Hcl⟩ := memberCrash.memberRestartFacts_cluster (hG := ⟨G, etcd_dist.atCtx L⟩) γ ρo id $$ Hrf
  imod ghost_map_alloc_empty (GF := GF) (K := Loc) (V := MemStorNamesRec) with ⟨%r, Hreg⟩
  ihave #Hpfo : idPfxInv (hG := ⟨G, etcd_dist.atCtx L⟩) ρo.ids.gen ρo.ids.pfx $$ []
  · iunfold etcdstart.memberRestartFacts at Hrf
    icases Hrf with ⟨-, -, -, -, #Hp, -⟩
    iexact Hp
  imod (idPfxInv_crash (Gg := G) (etcd_dist.atCtx L) (etcd_dist.atCtx L')
      (semL := sem) (semL' := sem) ρo.ids.gen ρo.ids.pfx) $$ Hpfo Hic with Hpfx
  ihave Hrf' := memberCrash.memberRestartFacts_gen (G := G) L L' γ ρo id $$ [Hpfx]
  · isplitr
    · iexact Hrf
    · iexact Hpfx
  ihave Hrf'' := memberCrash.memberRestartFacts_reg (hG := ⟨G, etcd_dist.atCtx L'⟩) γ ρo id r hρ.1 $$ Hrf'
  imodintro
  iexists r
  isplitr; · ipureintro; exact hρ
  isplitr; · iexact Hcl
  isplitl [Hrf'']; · iexact Hrf''
  iexact Hreg

end law

section rows
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

include sem package_sem in
/-- **The image rows of `srvCrashImageAtK` from an image of the data a crash leaves** (step 6; `crashImage_ofR`'s
middle, at the fresh registry `r`): an image `bkImg γ ρo i A D m` at a writer at raft's start (`ρo.rd.raft =
⟨γ, [], 0⟩`, `c0 = 0`) gives the rows at `γ' = {γ with reg := r}` and `ρ` (`ρo` with raft's names at `γ'`), the
committed-pair row from the term row (`bkTermRow_pair`). -/
theorem imageRowsK (γ : SrvRaft) (ρo : ReqNames) (r : GName) (i : w64) (A : List EntryModel) (D : backend.Data)
    (m : Membership) (hρ : ρo.rd.raft = ⟨γ, [], W64 0⟩) (hc0 : ρo.rd.kv.c0 = W64 0) :
    bkImg γ ρo i A D m ⊢
      iprop(⌜({ ρo with rd := { ρo.rd with raft := ⟨{ γ with reg := r }, [], W64 0⟩ } } : ReqNames).rd.raft.raft =
          { γ with reg := r } ∧ ρo.rd.kv.c0 = W64 0⌝ ∗
        srvRLogLb (⟨{ γ with reg := r }, [], W64 0⟩ : ServerRaftNames) A ∗
        ⌜uint.Z i = uint.Z (W64 0) + A.length ∧
          -- (A)/(D3), 2026-12-07: `bkImg`'s rest row
          (imageRestAt ρo.rd.kv γ.boot i ([] ++ A) D ∨
            (i = W64 0 ∧ D.lookup go!"alarm" = none ∧
              imageRestAt ρo.rd.kv γ.boot i ([] ++ A) (D.insert go!"alarm" ∅))) ∧
          imageStOk (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) ∧
          (claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim ρo.rd.kv ([] ++ A) ∧ mvcc.svKeyOk D) ∧ bkTermRow A D⌝ ∗
        (∃ u : Bool, mvcc.api.mvccImage D (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) u) ∗
        (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) ∗
        confAt γ.cl (uint.nat i) m ∗ confRowW γ.cl i D m) := by
  unfold bkImg
  rw [hρ]
  iintro ⟨#HA, %hi, Hmv, #Hconf, Hcw⟩
  obtain ⟨hi1, hi2, hi3, hcl, hi4⟩ := hi
  ihave #Hpair := bkTermRow_pair ⟨γ, [], W64 0⟩ A D i rfl rfl hi1 hi4 $$ HA
  have e1 : srvRLogLb (GF := GF) ⟨γ, [], W64 0⟩ A ⊢ srvRLogLb ⟨{ γ with reg := r }, [], W64 0⟩ A := .rfl
  isplitr; · ipureintro; exact ⟨rfl, hc0⟩
  isplitr; · iapply e1; iexact HA
  isplitr; · ipureintro; exact ⟨hi1, hi2, hi3, hcl, hi4⟩
  isplitl [Hmv]; · iexact Hmv
  isplitr; · iexact Hpair
  isplitr; · iexact Hconf
  iexact Hcw

end rows

end crashK
end EtcdGrove
end Perennial

/-
**R4 point 4: the backend payload's step law** (B4-R, 2026-12-05, `notes/etcd-crash-b4r-r4.md`, "Point 4"). The
crash-mode backend's commit invariant moves its payload `KB Dl Dn` at each commit by `kbStepI KB IC`
(`InvBackend.lean`), for every `Dl Dn`. For `srvKBW` (`CrashImageK.lean`) that law is not provable at any `IC` of
the committed data alone: the step must keep the counters' bounds `c ≤ metaIdxOf _ + 1`, `f ≤ metaIdxOf _`, which
`KB Dl Dn` relates to `Dl`/`Dn`, not to the new data `S`. (v2's `IC0 := ⌜S = D⌝` gives the identity only at
`Dn = D`.) The payload pinned at a floor `D0` does have one: `srvKBWF D0` bounds the counters by `D0`'s index and
asks of every data it names an index at least `D0`'s; its `IC` is `srvICF D0` (an image whose index is at least
`D0`'s). It implies `srvKBW` (`srvKBWF_srvKBW`). The old backend, the new one and `.kept`'s are its instances at
their opening data (`srvKBWF_open`). The certificate law (`kbIcLaw` at `srvICF`) is the open part (R1-c1).
Lean-first.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.CrashImageK

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace crashK

open Iris Iris.BI Iris.ProofMode Fs backend bkImage go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section kb
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

-- `srvKBWF` moved to `CrashImageK.lean` (R4 point 1: the slot's open row passes it).

/-- **The certificate at the floor `D0`**: the committed data is an image, at an index at least `D0`'s; (R2, decision
(4), etcd-grove-03 #50 7440349588) or the generation `γr` is retired (`srvRetired`, minted at the rename that unnamed
its file: the only commits that are not images, `applySnapshot`'s `oldbe.Close()` after the rename and its `syncDir`). -/
def srvICF (γ : SrvRaft) (ρo : ReqNames) (γr : GName) (D0 S : Data) : IProp GF :=
  iprop(srvRetired γr ∨ □ bkImgAny γ ρo S ∗ ⌜uint.nat (metaIdxOf D0) ≤ uint.nat (metaIdxOf S)⌝)

/-- An image at an index at least `D0`'s is a certificate (at any generation). -/
theorem srvICF_img (γ : SrvRaft) (ρo : ReqNames) (γr : GName) (D0 S : Data)
    (h : uint.nat (metaIdxOf D0) ≤ uint.nat (metaIdxOf S)) :
    □ bkImgAny (GF := GF) γ ρo S ⊢ □ srvICF γ ρo γr D0 S := by
  iintro #HI
  imodintro
  unfold srvICF
  iright
  iframe HI
  ipureintro; exact h

-- `srvKBWF_notRetired` (was `srvKBWF_srvKBW`), `srvKBWF_open`: in `CrashImageK.lean` with `srvKBWF`.

/-- **The step law of the floored payload** (`kbStepI` at `srvICF`): the new pair names `S` and one of the old two,
all images at an index at least `D0`'s, or the generation retired (by either side); the counters are untouched. -/
theorem srvKBWF_step (γ : SrvRaft) (ρo : ReqNames) (γm γf γr : GName) (D0 : Data) :
    ⊢ kbStepI (GF := GF) (srvKBWF γ ρo γm γf γr D0) (srvICF γ ρo γr D0) := by
  unfold kbStepI
  imodintro
  iintro %Dl %Dn %S HK #HI
  unfold srvKBWF srvICF bkPayload
  icases HK with ⟨HP, Hc, Hf⟩
  imodintro
  iframe Hc Hf
  icases HP with (#Hr | ⟨⟨#Hl, #Hn⟩, %hD⟩)
  · ileft; iexact Hr
  icases HI with (#Hr | ⟨#HS, %hS⟩)
  · ileft; iexact Hr
  iright
  by_cases hSn : S = Dn
  · simp only [hSn, ↓reduceIte]
    iframe Hl Hn
    ipureintro; exact hD
  · simp only [hSn, ↓reduceIte]
    iframe Hn HS
    ipureintro; exact ⟨hD.2, hS⟩

end kb

section renStepRow
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open Classical in
/-- **The `.recover` rename's row step** (B4-R R4 step 4; R2, decision (4), etcd-grove-03 #50 7440349588): at the
rename's commit (the lent `renStep`'s update), from the stopped row's live tokens, pending snapshot name ((A)) and
credits, the old backend's file
and payload taken out of its commit invariant after `Close` (`cmtKc_take`: `dbFileDurC B.i0 Dn ∗ KB Dl Dn` at the
old generation `B.γr`), the snapshot backend's file `is` settled at `Ds` with the certificate of `Ds` (an image at an
index at least `B.Dn`'s: `metaIdxOf B.Dn = c < j = metaIdxOf Ds`) and `db`'s claim at the rows' share with the
old-or-new promise (`nameCrash_rename`): the renamed row, its payload moved to the snapshot backend's generation
`B.γr1` (`srvKBWF_regen`, while `srvLive B.γr` refutes the retired arm) and stepped by `Ds`'s certificate
(`srvKBWF_step`), the old generation retired (`srvLive_retire`: the witness `srvICF`'s left arm names), and the snapshot
name shot at `(is, Ds)` (`srvSnap_shoot`, (A), etcd-grove-03 #50 7441459898). -/
theorem srvBkRow_renameStep (γ : SrvRaft) (B : SrvRowsB GF) (KT : IProp GF) (j : w64) (is : Ino) (Ds Dl Dn : Data)
    (E : CoPset) :
    ⌜∃ c, theFs GF = some c⌝ ∗ srvLive B.γr ∗ srvLive B.γr1 ∗ srvSnapPending B.γs ∗ £ 1 ∗ £ 1 ∗
      onFs (bbolt.fileHoldsMDurC B.i0 Dn) ∗ srvKBWF γ B.ρo B.γm B.γf B.γr B.Dn Dl Dn ∗
      onFs (bbolt.fileHoldsMDurC is Ds) ∗ □ bkImgAny γ B.ρo Ds ∗
      ⌜uint.nat (metaIdxOf B.Dn) ≤ uint.nat (metaIdxOf Ds)⌝ ∗
      onFs (bkRenNameHQ B.J B.i0 is srvRowShare) ⊢
    |={E}=> srvBkRowT B KT (fun g => srvKBWF γ B.ρo B.γm B.γf g B.Dn) (.renamed j) ∗ srvRetired B.γr ∗
      srvSnapShot B.γs is Ds := by
  iintro ⟨%hfs, Hv, Hv1, Hp, Hl1, Hl2, Hf0, HK, Hfs, #HI, %hI, Hn⟩
  ihave ⟨HK, Hv⟩ := srvKBWF_regen γ B.ρo B.γm B.γf B.γr B.γr1 B.Dn Dl Dn $$ [$HK $Hv]
  ihave #Hstep := srvKBWF_step (GF := GF) γ B.ρo B.γm B.γf B.γr1 B.Dn
  iunfold kbStepI at Hstep
  icases Hstep with #Hstep
  ihave #HIC := srvICF_img γ B.ρo B.γr1 B.Dn Ds hI $$ HI
  imod Hstep $$ %Dl %Dn %Ds HK HIC with HK
  imod srvLive_retire B.γr $$ Hv with #Hr
  imod srvSnap_shoot B.γs is Ds $$ Hp with #Hs
  imodintro
  iframe Hr Hs
  simp only [srvBkRowT]
  iframe Hv1
  isplitr
  · ipureintro; exact hfs
  isplitr [Hl1 Hl2]
  · iexists is, Ds, Dl, Dn
    iframe Hs Hf0 Hfs Hn HK
  · iapply (lc_split (n := 1) (m := 1)).2; iframe Hl1 Hl2

/-- **An image's settled file is the crash-mode open's settled file** (step 4, item 2): a settled file
(`fileHoldsMDurS`, what the snapshot directory keeps and `os.Rename` hands the lent update, (a)) of an image's data is
`fileHoldsMDurC`, the data being non-empty (`bkImgAny_not_fresh`, `fileHoldsMDurS_C`). -/
theorem bkImg_fileHoldsMDurS_C (γ : SrvRaft) (ρ : ReqNames) (i : Ino) (D : Data) :
    □ bkImgAny (GF := GF) γ ρ D ∗ onFs (bbolt.fileHoldsMDurS i D) ⊢ onFs (bbolt.fileHoldsMDurC i D) := by
  by_cases hD : D = ∅
  · iintro ⟨#HI, -⟩
    iexfalso
    iapply bkImgAny_not_fresh γ ρ D (Or.inl hD) $$ HI
  · rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
    · simp only [onFs_none hfs]
      iintro ⟨-, H⟩; iexact H
    · letI := S; letI := ok; letI := has
      simp only [onFs_some hfs]
      iintro ⟨-, H⟩
      iapply bbolt.fileHoldsMDurS_C i D hD $$ H

open Classical in
/-- **`srvBkRow_renameStep` from the settled file `os.Rename` hands the update** ((a), step 4, item 2): the snapshot
file as the snapshot directory keeps it (`fileHoldsMDurS`), upgraded by `bkImg_fileHoldsMDurS_C` with `Ds`'s image. -/
theorem srvBkRow_renameStepS (γ : SrvRaft) (B : SrvRowsB GF) (KT : IProp GF) (j : w64) (is : Ino) (Ds Dl Dn : Data)
    (E : CoPset) :
    ⌜∃ c, theFs GF = some c⌝ ∗ srvLive B.γr ∗ srvLive B.γr1 ∗ srvSnapPending B.γs ∗ £ 1 ∗ £ 1 ∗
      onFs (bbolt.fileHoldsMDurC B.i0 Dn) ∗ srvKBWF γ B.ρo B.γm B.γf B.γr B.Dn Dl Dn ∗
      onFs (bbolt.fileHoldsMDurS is Ds) ∗ □ bkImgAny γ B.ρo Ds ∗
      ⌜uint.nat (metaIdxOf B.Dn) ≤ uint.nat (metaIdxOf Ds)⌝ ∗
      onFs (bkRenNameHQ B.J B.i0 is srvRowShare) ⊢
    |={E}=> srvBkRowT B KT (fun g => srvKBWF γ B.ρo B.γm B.γf g B.Dn) (.renamed j) ∗ srvRetired B.γr ∗
      srvSnapShot B.γs is Ds := by
  iintro ⟨%hfs, Hv, Hv1, Hp, Hl1, Hl2, Hf0, HK, Hfs, #HI, %hI, Hn⟩
  ihave Hfs := bkImg_fileHoldsMDurS_C γ B.ρo is Ds $$ [$HI $Hfs]
  iapply srvBkRow_renameStep γ B KT j is Ds Dl Dn E
  iframe Hv Hv1 Hp Hl1 Hl2 Hf0 HK Hfs HI Hn
  ipureintro; exact ⟨hfs, hI⟩

end renStepRow

end crashK
end EtcdGrove
end Perennial

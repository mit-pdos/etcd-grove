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
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RenStep

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace crashK

open Iris Iris.BI Iris.ProofMode Fs backend bkImage go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section codeQ
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- (hNS H7, N4 (b1)) **What a lent open's commit leaves code** (`newFileM`'s `Qc` for `srvOpen0Lent`, `srvOpen1Lent`):
its witness at `ph` and a quarter of the claim on `db` of `J`. Code's half of the claim is split in quarters for the
open: one is the caller's part `osCrOwn` (`qo = some ¼`), one stays in the update to agree with the rows' history, where
it joins the rows' half (`r = ¾`); the commit hands the `¾` back as the rows' half and this quarter, which the open's
closing wand joins with the caller's part again. -/
def srvCodeQc (Wt : RowPh → IProp GF) (ph : RowPh) (J : Ino) : Option (Nat × Nat × Ino) × Ino → IProp GF :=
  fun _ => iprop(Wt ph ∗ onFs iprop(∃ hh : NamesH, osNames J (.only [go!"db"]) (DFrac.own Qp.quarter) hh))

private theorem srvRowShare_quarters : srvRowShare = Qp.quarter + Qp.quarter :=
  Subtype.ext (by simp only [srvRowShare, Qp.val_half, Qp.val_one, Qp.val_add, Qp.val_quarter]; grind)

private theorem threeQuarters_srvRowShare : Qp.threeQuarters = srvRowShare + Qp.quarter :=
  Subtype.ext (by simp only [srvRowShare, Qp.val_half, Qp.val_one, Qp.val_add, Qp.val_quarter,
    Qp.val_threeQuarters]; grind)

end codeQ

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
its file: the only commits that are not images, `applySnapshot`'s `oldbe.Close()` after the rename and its `syncDir`).
(d6 (C), 2026-12-08; plan `d6-2b-3b4-plan.md` §3 step 4b) **Relational**: at the old committed data `Dn` too, the
image's index at least `Dn`'s, with the stored index's lower bound `γq` at it (the floor half, `kbIcLaw_floor`, once
the batch lock holds `γq`'s authority, 4a′). (cindex step 2, T6, (b2), 2026-12-10) Its image `bkImgAny` carries the
stored raft-term key's certificate (`bkImg`'s `rkCert`), so the open law at it (`kbIcLaw` at `srvICF`,
`kbIcLaw_srvICF`, d6 step a3) owes it too. The raft-term key's certificate (cindex step 2, (b2)) is true of Go: the stored key with rt ≠ 0 is written only by
`UnsafeSave` from the certified triple (schema/cindex.go:83-86, cindex.go:149), so it is certified (T3′). -/
def srvICF (γ : SrvRaft) (ρo : ReqNames) (γr γq : GName) (D0 Dn S : Data) : IProp GF :=
  iprop(srvRetired γr ∨ □ bkImgAny γ ρo S ∗
    ⌜uint.nat (metaIdxOf D0) ≤ uint.nat (metaIdxOf S) ∧ uint.nat (metaIdxOf Dn) ≤ uint.nat (metaIdxOf S)⌝ ∗
    monoNatLbOwn γq (uint.nat (metaIdxOf S)))

/-- An image at an index at least `D0`'s and `Dn`'s, with the floor's lower bound at it, is a certificate (at any
generation). -/
theorem srvICF_img (γ : SrvRaft) (ρo : ReqNames) (γr γq : GName) (D0 Dn S : Data)
    (h : uint.nat (metaIdxOf D0) ≤ uint.nat (metaIdxOf S)) (hn : uint.nat (metaIdxOf Dn) ≤ uint.nat (metaIdxOf S)) :
    □ bkImgAny (GF := GF) γ ρo S ∗ monoNatLbOwn γq (uint.nat (metaIdxOf S)) ⊢ □ srvICF γ ρo γr γq D0 Dn S := by
  iintro ⟨#HI, #Hq⟩
  imodintro
  unfold srvICF
  iright
  iframe HI Hq
  ipureintro; exact ⟨h, hn⟩

-- `srvKBWF_notRetired` (was `srvKBWF_srvKBW`), `srvKBWF_open`: in `CrashImageK.lean` with `srvKBWF`.

open Classical in
/-- **The floored payload moves to a new committed data `S`** (the step law's body, and the `.recover` rename's, which
is not a commit, `srvBkRow_renameStep`): from an image of `S` at an index at least `D0`'s with the floor's lower bound at
it (or the generation retired, by either side), the new pair names `S` and one of the old two; the counters and the
persisted-index floor are untouched. -/
theorem srvKBWF_move (γ : SrvRaft) (ρo : ReqNames) (γm γf γq γpf γr : GName) (D0 Dl Dn S : Data) :
    srvKBWF (GF := GF) γ ρo γm γf γq γpf γr D0 Dl Dn ∗
      (srvRetired γr ∨ □ bkImgAny γ ρo S ∗ ⌜uint.nat (metaIdxOf D0) ≤ uint.nat (metaIdxOf S)⌝ ∗
        monoNatLbOwn γq (uint.nat (metaIdxOf S))) ⊢
    srvKBWF γ ρo γm γf γq γpf γr D0 (if S = Dn then Dl else Dn) S := by
  unfold srvKBWF bkPayload
  iintro ⟨⟨HP, Hc, Hf, #Hq0, Hpf⟩, HI⟩
  iframe Hc Hf Hq0 Hpf
  icases HP with (#Hr | ⟨⟨#Hl, #Hn⟩, %hD, #Hql, #Hqn⟩)
  · ileft; iexact Hr
  icases HI with (#Hr | ⟨#HS, %hS, #HqS⟩)
  · ileft; iexact Hr
  iright
  by_cases hSn : S = Dn
  · simp only [hSn, ↓reduceIte]
    iframe Hl Hn Hql Hqn
    ipureintro; exact hD
  · simp only [hSn, ↓reduceIte]
    iframe Hn HS Hqn HqS
    ipureintro; exact ⟨hD.2, hS⟩

open Classical in
/-- **The step law of the floored payload** (`kbStepI` at the relational `srvICF`): `srvKBWF_move` (the certificate's
bound at the old committed data `Dn` is not needed: the counters are bounded by `D0`'s index). -/
theorem srvKBWF_step (γ : SrvRaft) (ρo : ReqNames) (γm γf γq γpf γr : GName) (D0 : Data) :
    ⊢ kbStepI (GF := GF) (srvKBWF γ ρo γm γf γq γpf γr D0) (fun Dn S => srvICF γ ρo γr γq D0 Dn S) := by
  unfold kbStepI
  dsimp only
  imodintro
  iintro %Dl %Dn %S HK #HI
  imodintro
  iapply srvKBWF_move γ ρo γm γf γq γpf γr D0 Dl Dn S
  iframe HK
  unfold srvICF
  icases HI with (#Hr | ⟨#HS, %hS, #HqS⟩)
  · ileft; iexact Hr
  · iright; iframe HS HqS; ipureintro; exact hS.1

/-- (d6 (3b), 2026-12-07; d6 (C), 2026-12-08: the output `monoNatLbOwn γpf (idx Dn)`, until then `True`) **The floored
payload's resync** (`kbSyncI`): the payload at `(Dl, Dn)` holds at `(Dn, Dn)` (its images and bounds are per data), the
persisted-index floor raised to at least `Dn`'s index. -/
theorem srvKBWF_sync (γ : SrvRaft) (ρo : ReqNames) (γm γf γq γpf γr : GName) (D0 : Data) :
    ⊢ kbSyncI (GF := GF) (srvKBWF γ ρo γm γf γq γpf γr D0)
        (fun D => monoNatLbOwn γpf (uint.nat (metaIdxOf D))) := by
  unfold kbSyncI
  imodintro
  iintro %Dl %Dn HK
  unfold srvKBWF bkPayload
  icases HK with ⟨HP, Hc, Hf, #Hq0, ⟨%pf, Hpa⟩⟩
  imod mono_nat_own_update (max pf (uint.nat (metaIdxOf Dn))) (Nat.le_max_left _ _) $$ Hpa with ⟨Hpa, #Hlb⟩
  ihave #Hlb' := monoNatLbOwn_le (uint.nat (metaIdxOf Dn)) (Nat.le_max_right _ _) $$ Hlb
  imodintro
  isplitl [HP Hc Hf Hpa]
  · iframe Hc Hf Hq0
    isplitl [HP]
    · icases HP with (#Hr | ⟨⟨#Hl, #Hn⟩, %hD, #Hql, #Hqn⟩)
      · ileft; iexact Hr
      · iright
        iframe Hn Hqn
        ipureintro; exact ⟨hD.2, hD.2⟩
    · iexists max pf (uint.nat (metaIdxOf Dn)); iexact Hpa
  · iintro !>; iexact Hlb'

/-- (d6 (3b) step 4c, 2026-12-07) **The floor half of the certificate law**: with the batch lock's resource at
`metaTMR`'s `Q` the authority `monoNatAuthOwn γq 1` of the stored index (`Pk`), a payload `KB Dl Dn` that holds a
lower bound of `γq` at `Dn`'s index (`hKB`, persistent and kept) certifies every committed `S` the inputs name: its
index is at least `Dn`'s, and the lower bound moves to it (the hook keys of `obsInX` and of `metaTMR` agree, so
`S`'s index is the stored `mm.1`). No invariant is opened; the inputs come back unchanged. Generic in `KB`. -/
theorem kbIcLaw_floor (cl : Cluster) (γA' : ApplyNames) (π : ApplyPhys) (γB : BNames) (P : BParams)
    (hP : ciKeys P) (W Ir : IProp GF) (γq : GName) (KB : Data → Data → IProp GF)
    (hKB : ∀ Dl Dn, KB Dl Dn ⊢ KB Dl Dn ∗ monoNatLbOwn γq (uint.nat (metaIdxOf Dn))) :
    ⊢ kbIcLaw γB P W
        (batchLockInv γA' (metaTMR cl π γB P Ir (fun a => monoNatAuthOwn γq 1 (uint.nat a)))) KB
        (fun Dn S => iprop(⌜uint.nat (metaIdxOf Dn) ≤ uint.nat (metaIdxOf S)⌝ ∗
          monoNatLbOwn γq (uint.nat (metaIdxOf S)))) := by
  have hx : ∀ (S : Data) (X : VData) (n : Nat),
      obsInX (GF := GF) γB P W
          (batchLockInv γA' (metaTMR cl π γB P Ir (fun a => monoNatAuthOwn γq 1 (uint.nat a)))) S X ∗
        monoNatLbOwn γq n ⊢
      (⌜n ≤ uint.nat (metaIdxOf S)⌝ ∗ monoNatLbOwn γq (uint.nat (metaIdxOf S))) ∗
        (obsInX γB P W
          (batchLockInv γA' (metaTMR cl π γB P Ir (fun a => monoNatAuthOwn γq 1 (uint.nat a)))) S X ∗
          monoNatLbOwn γq n) := by
    intro S X n
    apply persistent_entails_right
    iintro ⟨Ho, #Hlb⟩
    iunfold obsInX at Ho
    icases Ho with ⟨-, HPk, -, -, Hh, -, -⟩
    iunfold batchLockInv at HPk
    icases HPk with ⟨%mm, -, HTM, -⟩
    iunfold metaTMR at HTM
    icases HTM with ⟨⟨%S', Hk, %HmS, -⟩, -, HQ⟩
    iunfold hkOwn at Hh Hk
    icombine Hh Hk gives %Hd
    obtain ⟨-, Hd⟩ := Hd
    have hS : metaIs S mm := metaIs_of_hkData hP Hd.symm HmS
    rw [metaIdxOf_encMeta hS.1]
    ihave #Hlb' := monoNatLbOwn_get γq 1 (uint.nat mm.1) $$ HQ
    icases monoNatLbOwn_valid γq 1 (uint.nat mm.1) n $$ HQ Hlb with %Hv
    iframe Hlb'
    ipureintro; exact Hv.2
  unfold kbIcLaw
  iintro !> %Dl %Dn %S %X HK Ho
  ihave ⟨HK, #Hlb⟩ := hKB Dl Dn $$ HK
  ihave ⟨#Hic, Ho, -⟩ := hx S X (uint.nat (metaIdxOf Dn)) $$ [Ho]
  · iframe Ho Hlb
  imodintro
  iframe HK Ho
  iintro !>
  iexact Hic

/-- (M5kb, 2026-12-10) **The stored index's authority moves with every save** (`metaTMR_after_save`'s mover `hQ` at
`Q := monoNatAuthOwn γq 1 ∘ idx`, `kbIcLaw_floor`'s resource): a save stores an index not below the stored one (the
premise `hk` of `metaTMR_after_save`, which the hook theorems discharge from `commit_save_auR`'s `Hmono`: the
non-decreasing callers of `schema.UnsafeUpdateConsistentIndex`), so the authority follows it. With 4a's hook theorems
(`ci_hook_backend` …, taking `Q`/`hQ`) and `kbIcLaw_floor` this is the certificate's order half once the server's opens
hand the batch lock `γq`'s authority (4a′, open). -/
theorem monoNatAuth_hQ (γq : GName) :
    ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗
      monoNatAuthOwn (GF := GF) γq 1 (uint.nat a) ==∗ monoNatAuthOwn γq 1 (uint.nat b)) := by
  iintro !> %a %b %hab Ha
  imod mono_nat_own_update (uint.nat b) (by word) $$ Ha with ⟨Ha, -⟩
  imodintro
  iexact Ha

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
`B.γr1` (`srvKBWF_regen`, while `srvLive B.γr` refutes the retired arm) and moved to `Ds` by its image (`srvKBWF_move`;
d6 (C): with the floor's lower bound at `Ds`'s index, code's, not by the step law, whose certificate would also bound the
old committed data's index by `Ds`'s), the old generation retired (`srvLive_retire`: the witness `srvICF`'s left arm names), and the snapshot
name shot at `(is, Ds)` (`srvSnap_shoot`, (A), etcd-grove-03 #50 7441459898). -/
theorem srvBkRow_renameStep (γ : SrvRaft) (B : SrvRowsB GF) (KT : IProp GF) (j : w64) (is : Ino) (Ds Dl Dn : Data)
    (E : CoPset) :
    ⌜∃ c, theFs GF = some c⌝ ∗ srvLive B.γr ∗ srvLive B.γr1 ∗ srvSnapPending B.γs ∗ £ 1 ∗ £ 1 ∗
      onFs (bbolt.fileHoldsMDurC B.i0 Dn) ∗ srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf B.γr B.Dn Dl Dn ∗
      onFs (bbolt.fileHoldsMDurC is Ds) ∗ □ bkImgAny γ B.ρo Ds ∗
      ⌜uint.nat (metaIdxOf B.Dn) ≤ uint.nat (metaIdxOf Ds)⌝ ∗ monoNatLbOwn B.γq (uint.nat (metaIdxOf Ds)) ∗
      onFs (bkRenNameHQ B.J B.i0 is srvRowShare) ⊢
    |={E}=> srvBkRowT B KT (fun g => srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf g B.Dn) (.renamed j) ∗ srvRetired B.γr ∗
      srvSnapShot B.γs is Ds := by
  iintro ⟨%hfs, Hv, Hv1, Hp, Hl1, Hl2, Hf0, HK, Hfs, #HI, %hI, #HqS, Hn⟩
  ihave ⟨HK, Hv⟩ := srvKBWF_regen γ B.ρo B.γm B.γf B.γq B.γpf B.γr B.γr1 B.Dn Dl Dn $$ [$HK $Hv]
  ihave HK := srvKBWF_move γ B.ρo B.γm B.γf B.γq B.γpf B.γr1 B.Dn Dl Dn Ds $$ [HK]
  · iframe HK
    iright; iframe HI HqS; ipureintro; exact hI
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

/-- **A live payload's data is not empty** (#88 B7: `newFileM`'s `fileHoldsMDurCI` back to `fileHoldsMDurC` at the
lent opens' aborts): its retired arm refuted by the live token, its images (`bkPayload`) are of no empty data
(`bkImgAny_not_fresh`). -/
theorem srvKBWF_live_ne (γ : SrvRaft) (ρo : ReqNames) (γm γf γq γpf γr : GName) (D0 Dl Dn : Data) :
    srvKBWF (GF := GF) γ ρo γm γf γq γpf γr D0 Dl Dn ∗ srvLive γr ⊢
      ⌜Dn ≠ ∅⌝ ∗ srvKBWF γ ρo γm γf γq γpf γr D0 Dl Dn ∗ srvLive γr := by
  unfold srvKBWF bkPayload
  iintro ⟨⟨Hp, Hc, Hf, Hq0, Hpf⟩, Hv⟩
  icases Hp with (#Hr | ⟨⟨#H1, #H2⟩, %hD, #Hql, #Hqn⟩)
  · iexfalso; iapply srvLive_retired γr $$ [$Hv $Hr]
  by_cases h0 : Dn = ∅
  · iexfalso; iapply bkImgAny_not_fresh γ ρo Dn (Or.inl h0) $$ H2
  iframe Hv Hc Hf Hq0 Hpf
  isplitr
  · ipureintro; exact h0
  iright
  iframe H1 H2 Hql Hqn
  ipureintro; exact hD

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
      onFs (bbolt.fileHoldsMDurC B.i0 Dn) ∗ srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf B.γr B.Dn Dl Dn ∗
      onFs (bbolt.fileHoldsMDurS is Ds) ∗ □ bkImgAny γ B.ρo Ds ∗
      ⌜uint.nat (metaIdxOf B.Dn) ≤ uint.nat (metaIdxOf Ds)⌝ ∗ monoNatLbOwn B.γq (uint.nat (metaIdxOf Ds)) ∗
      onFs (bkRenNameHQ B.J B.i0 is srvRowShare) ⊢
    |={E}=> srvBkRowT B KT (fun g => srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf g B.Dn) (.renamed j) ∗ srvRetired B.γr ∗
      srvSnapShot B.γs is Ds := by
  iintro ⟨%hfs, Hv, Hv1, Hp, Hl1, Hl2, Hf0, HK, Hfs, #HI, %hI, #HqS, Hn⟩
  ihave Hfs := bkImg_fileHoldsMDurS_C γ B.ρo is Ds $$ [$HI $Hfs]
  iapply srvBkRow_renameStep γ B KT j is Ds Dl Dn E
  iframe Hv Hv1 Hp Hl1 Hl2 Hf0 HK Hfs HI HqS Hn
  ipureintro; exact ⟨hfs, hI⟩

end renStepRow

/-! ### The lent rename (B4-R R4 step 4, item 2: the `.recover` rename's `renStep` instance over the slot's rows) -/

section renStepLent
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open Classical in
/-- **The `.recover` rename's update, lent from the slot's rows** (B4-R R4 step 4, item 2; (J1), etcd-grove-03 #50
7442029890): the `renStep` code passes `OpenSnapshotBackend` at the rename of `<j>.snap.db` onto `dst = dsn/db`, with the
rows' share `½` of `db`'s claim (`s2 := some srvRowShare`) at the directory `B.J`. Its opening opens `srvFilesLent` at
`⟨w, .stopped⟩` (code's witness `Wt`), joins the row's `½` of `db`'s claim with code's lent half (`osNames_agree`, the
same directory by (J1), the name `db` by the names' validity), and takes the old backend's file and payload out of its
commit invariant (`cmtKc_take`, with code's `recClosed γo` and the row's `token B.γt`). An abort puts them back
(`cmtKc_untake`) and closes the rows at `.stopped`; so does a commit with no effect. A commit that renamed mints `db`'s
old-or-new promise (`nameCrash_rename`), steps the row (`srvBkRow_renameStepS`: the old generation retired, `γs` shot at
`(is, Ds)`) and closes the rows at `⟨w, .renamed j⟩`, leaving code the witness there and `srvSnapShot B.γs is Ds`. The
snapshot's certificate (`bkImgAny γ B.ρo Ds`) and index (`metaIdxOf B.Dn ≤ metaIdxOf Ds`, item 3) are code's, and
(d6 (C)) the stored index's lower bound at `Ds`'s index (`monoNatLbOwn B.γq`). -/
theorem srvRenStepLent (Nk : Namespace) (hNk : (↑Nk : CoPset) ⊆ osAuMask)
    (hcmt : (↑cmtN : CoPset) ⊆ osAuMask \ ↑Nk)
    (Wt : RowPh → IProp GF) (γ : SrvRaft) (id : w64) (dd : GoString) (B : SrvRowsB GF) (KT KP : IProp GF)
    (w : WalPh) (j : w64) (γo : BNames) (P : BParams) (W Pk : IProp GF) (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout : GName)
    (γd : DBNames) (src dst dsn : GoString) (Ds : Data) (hdst : dst = child dsn go!"db") :
    srvFilesLent Nk Wt (srvRowsT id B KT (fun g => srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf g B.Dn))
        (srvRowsP dd B KP (fun g => srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf g B.Dn)) ∗
      cmtInvKc γo P W Pk B.i0 (srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf B.γr B.Dn) IC Out gic gout B.γt ∗ recClosed γo ∗
      □ bkImgAny γ B.ρo Ds ∗ ⌜uint.nat (metaIdxOf B.Dn) ≤ uint.nat (metaIdxOf Ds)⌝ ∗
      monoNatLbOwn B.γq (uint.nat (metaIdxOf Ds)) ∗ Wt ⟨w, .stopped⟩ ⊢
    renStep src dst γd none (some srvRowShare) B.J (fun i => onFs (bbolt.fileHoldsMDurS i Ds))
      (fun is => iprop(Wt ⟨w, .renamed j⟩ ∗ srvSnapShot B.γs is Ds)) := by
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · iintro -
    unfold renStep
    ileft; ipureintro; exact hfs
  letI := S; letI := ok; letI := has
  have hfs' : ∃ c, theFs GF = some c := ⟨_, hfs⟩
  have hdb : NameOk go!"db" := by unfold NameOk; decide
  unfold renStep
  simp only [onFs_some hfs, fracPlus]
  iintro ⟨#Hlent, #Hinv, #Hrc, #HI, %hI, #HqS, HW⟩
  iunfold srvFilesLent at Hlent
  iright
  iintro %R %d %bs %bt %is %i0 %h %h' %l1 %l2 %hp #_ H1 H2 HF
  obtain ⟨-, hdst', -, hbt, -, -⟩ := hp
  have hbdb : bt = go!"db" := by
    have h1 := congrArg baseOf (hdst'.symm.trans hdst)
    rwa [Fs.baseOf_child' _ _ hbt, Fs.baseOf_child' _ _ hdb] at h1
  subst hbdb
  iapply osAUnc_coiter _ _ _ iprop((osNames B.J (.only [bs]) (DFrac.own l1) h ∗
      osNames B.J (.only [go!"db"]) (DFrac.own l2) h') ∗ bbolt.fileHoldsMDurS is Ds ∗ Wt ⟨w, .stopped⟩)
    $$ [] [$H1 $H2 $HF $HW]
  iintro !> ⟨⟨H1, H2⟩, HF, HW⟩
  unfold osAUncPre
  iintro Hnc
  -- the rows at `.stopped`
  imod Hlent $$ %osAuMask %(⟨w, .stopped⟩ : RowPh) %hNk HW Hnc with ⟨Hnc, HT, #HP, Hcl⟩
  isimp only [srvRowsT, srvBkRowT, onFs_some hfs, bkNameHQ] at HT
  icases HT with ⟨HWal, -, ⟨%h0, Hn0, #Hc0⟩, Hl1, Hl2, Htok, Hv, Hv1, Hpend⟩
  -- the old backend's file and payload taken (code's `recClosed`, the row's token)
  imod cmtKc_take γo P W Pk B.i0 (srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf B.γr B.Dn) IC Out gic gout B.γt (osAuMask \ ↑Nk)
      (fun _ _ => inferInstance) hcmt $$ [$Hinv $Hrc $Htok $Hnc] with ⟨Hnc, #Hst, %Dl, %Dn, Hfd, HK, #Hra⟩
  -- the row's half of `db`'s claim joins code's lent one ((J1): the same directory)
  icases osNames_agree B.J (.only [go!"db"]) _ _ h0 h' $$ Hn0 H2 with %hh
  subst hh
  ihave H2 := (osNames_frac B.J (.only [go!"db"]) l2 srvRowShare h0).2 $$ [H2 Hn0]
  · iframe H2 Hn0
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ osAuMask \ ↑Nk from Std.LawfulSet.empty_subset)) with Hmcl
  imodintro
  isplitl [H1 H2]
  · iframe H1 H2
  iframe Hnc
  isplit
  · -- abort: the file and payload back, the rows closed at `.stopped`
    iintro ⟨H1, H2⟩
    imod Hmcl with -
    icases (osNames_frac B.J (.only [go!"db"]) l2 srvRowShare h0).1 $$ H2 with ⟨H2, Hn0⟩
    imod cmtKc_untake γo P W Pk B.i0 (srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf B.γr B.Dn) IC Out gic gout B.γt (osAuMask \ ↑Nk) Dl Dn
      hcmt hfs' $$ [$Hinv $Hst $Hra $Hfd $HK] with Htok
    imod Hcl $$ %(⟨w, .stopped⟩ : RowPh) %(Std.IsPreorder.le_refl _) [HWal Hn0 Hl1 Hl2 Htok Hv Hv1 Hpend] [] with HW
    · isimp only [srvRowsT, srvBkRowT, onFs_some hfs, bkNameHQ]
      iframe HWal Hl1 Hl2 Htok Hv Hv1 Hpend
      isplitr
      · ipureintro; exact hfs'
      iexists h0
      iframe Hn0 Hc0
    · iexact HP
    try dsimp only
    imodintro
    iframe HF HW
    iframe H1 H2
  · -- commit
    iintro %o Hβ
    imod Hmcl with -
    rcases o with _ | ⟨x, s⟩
    · -- no effect: as the abort
      isimp only [renFileOut, Fs.logOut, Fs.claimOut] at Hβ
      isimp only [renFileOut, Fs.logOut, Fs.claimOut]
      icases Hβ with ⟨-, H1, H2⟩
      icases (osNames_frac B.J (.only [go!"db"]) l2 srvRowShare h0).1 $$ H2 with ⟨H2, Hn0⟩
      imod cmtKc_untake γo P W Pk B.i0 (srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf B.γr B.Dn) IC Out gic gout B.γt (osAuMask \ ↑Nk) Dl Dn
        hcmt hfs' $$ [$Hinv $Hst $Hra $Hfd $HK] with Htok
      imod Hcl $$ %(⟨w, .stopped⟩ : RowPh) %(Std.IsPreorder.le_refl _) [HWal Hn0 Hl1 Hl2 Htok Hv Hv1 Hpend] []
        with -
      · isimp only [srvRowsT, srvBkRowT, onFs_some hfs, bkNameHQ]
        iframe HWal Hl1 Hl2 Htok Hv Hv1 Hpend
        isplitr
        · ipureintro; exact hfs'
        iexists h0
        iframe Hn0 Hc0
      · iexact HP
      try dsimp only
      imodintro
      iframe H1 H2
      iintro %hs
      cases hs
    · -- renamed: `db`'s old-or-new promise, the row stepped, the rows closed at `.renamed j`
      isimp only [renFileOut, Fs.logOut, Fs.claimOut] at Hβ
      isimp only [renFileOut, Fs.logOut, Fs.claimOut]
      icases Hβ with ⟨Hlog, H1, H2⟩
      icases (osNames_frac B.J (.only [go!"db"]) l2 srvRowShare _).1 $$ H2 with ⟨H2, Hn0⟩
      have hwd : (renFileEnt B.J bs B.J go!"db" is h0 s).op.Writes B.J go!"db" := by
        unfold renFileEnt
        exact Or.inl (by simp [Fs.MetaOp.slots])
      have hcd : (<[go!"db" := Fs.Node.file is]> h0.cur) !! go!"db" = some (Fs.Node.file is) :=
        GMap.lookup_insert _ _ _
      ihave #Hc1 := nameCrash_rename (hd := h0) (i0 := B.i0) (x := x) hwd hcd $$ Hc0
      ihave Hren : onFs (bkRenNameHQ B.J B.i0 is srvRowShare) $$ [Hn0]
      · simp only [onFs_some hfs, bkRenNameHQ]
        iexists _
        iframe Hn0 Hc1
      ihave HF : onFs (bbolt.fileHoldsMDurS is Ds) $$ [HF]
      · simp only [onFs_some hfs]; iexact HF
      iunfold dbFileDurC at Hfd
      imod srvBkRow_renameStepS γ B KT j is Ds Dl Dn (osAuMask \ ↑Nk) $$ [Hv Hv1 Hpend Hl1 Hl2 Hfd HK HF Hren]
        with ⟨Hrow, -, #Hs⟩
      · iframe Hv Hv1 Hpend Hl1 Hl2 Hfd HK HF Hren HI HqS
        ipureintro; exact ⟨hfs', hI⟩
      have hle : (⟨w, .stopped⟩ : RowPh) ≤ ⟨w, .renamed j⟩ :=
        ⟨Std.IsPreorder.le_refl w, by simp [BkPh.rank], fun j1 j2 h1 _ => by simp [BkPh.idx] at h1⟩
      imod Hcl $$ %(⟨w, .renamed j⟩ : RowPh) %hle [HWal Hrow] [] with HW
      · isimp only [srvRowsT]
        iframe HWal Hrow
      · inext
        imodintro
        isimp only [srvRowsP, srvBkRowP] at HP
        isimp only [srvRowsP, srvBkRowP]
        icases HP with ⟨#HWP, #HSh, -⟩
        iframe HWP HSh
      try dsimp only
      imodintro
      iframe Hlog H1 H2
      iintro -
      iframe HW Hs

/-- **The floored payload read at the snapshot backend's opening data** (item 2): `srvKBWF … D0 X Ds` gives the
payload at `(Ds, Ds)` (`bkPayload X Ds` names `Ds`'s image, and its floor bound), and back (the persistent `X` side
kept). -/
theorem srvKBWF_top (γ : SrvRaft) (ρo : ReqNames) (γm γf γq γpf γr : GName) (D0 X Ds : Data) :
    srvKBWF (GF := GF) γ ρo γm γf γq γpf γr D0 X Ds ⊢
      srvKBWF γ ρo γm γf γq γpf γr D0 Ds Ds ∗
        (srvKBWF γ ρo γm γf γq γpf γr D0 Ds Ds -∗ srvKBWF γ ρo γm γf γq γpf γr D0 X Ds) := by
  unfold srvKBWF bkPayload
  iintro ⟨Hp, Hc, Hf, #Hq0, Hpf⟩
  icases Hp with (#Hr | ⟨⟨#HX, #HD⟩, %hD, #HqX, #HqD⟩)
  · isplitl [Hc Hf Hpf]
    · iframe Hc Hf Hq0 Hpf; ileft; iexact Hr
    · iintro ⟨-, Hc, Hf, -, Hpf⟩; iframe Hc Hf Hq0 Hpf; ileft; iexact Hr
  · isplitl [Hc Hf Hpf]
    · iframe Hc Hf Hq0 Hpf
      iright
      iframe HqD
      isplitr
      · isplitl
        · iexact HD
        · iexact HD
      · ipureintro; exact ⟨hD.2, hD.2⟩
    · iintro ⟨-, Hc, Hf, -, Hpf⟩
      iframe Hc Hf Hq0 Hpf
      iright
      iframe HqX HqD
      isplitr
      · isplitl
        · iexact HX
        · iexact HD
      · ipureintro; exact hD

/-- (B4-R R7) **What `srvOpen1Lent`'s commit leaves code** ((P1)'s treatment, as `srvOpen0Lent`'s `Qc`): the witness
at `⟨w, .open1 j⟩` and code's half of the claim on the renamed name `dst` in the rows' directory `B.J`, at the
renamed inode, which the shot `srvSnapShot B.γs i D` names (the inode and the data are the call's, so `rsbRecPreM`'s
`Qc` and `specRestartAtM`'s `QcJ j`, fixed before them, hold them under `∃`). -/
def srvOpen1Qc (Wt : RowPh → IProp GF) (B : SrvRowsB GF) (w : WalPh) (j : w64) (dst : GoString) : IProp GF :=
  iprop(Wt ⟨w, .open1 j⟩ ∗ ∃ (i : Ino) (D : Data), srvSnapShot B.γs i D ∗ onFs (nameAtFQJ dst srvRowShare i B.J))

open Classical in
/-- **The `.recover` case's `renamed → open1` update, lent from the slot's rows** (B4-R R4 step 4, item 2; (O2′),
ledger 2026-12-05): the crash-mode file input `newFileM` code passes `OpenBackend` for the snapshot backend, built from
`OpenSnapshotBackend`'s continuation (the renamed name at code's half, durable: `fileAtID`, with what the lent rename
left, code's witness at `⟨w, .renamed j⟩` and the shot `srvSnapShot B.γs is Ds`). Its opening opens `srvFilesLent` at
`⟨w, .renamed j⟩`, joins the row's `½` of `db`'s claim with code's (`osNames_agree`: the same history), and hands the
open the snapshot's settled file and the payload at `(Ds, Ds)` (`srvKBWF_top`); an abort closes the rows unchanged.
The commit closes them at `⟨w, .open1 j⟩` with the open's record (`bkRecAt`, persistent), code's crashed-side token
`token B.γt1`, and the row's half of the claim with code's durable promise (`durNamed is`, at the same history), and
leaves code the witness there, (B4-R R7, (P1)'s treatment) with code's half of the claim on the renamed name and the
shot naming its inode (`srvOpen1Qc`; code keeps half of the directory's side for it, as `srvOpen0Lent`). (hNS H7, N4
(b1)) As `srvOpen0Lent`, code's half of the claim in quarters (`srvCodeQc`), joined back by the open's closing wand into
`srvOpen1Qc`; the open's mode no longer names the inode: the outcome's is `is`, the renamed name's file (`crIno`). -/
theorem srvOpen1Lent (Nk : Namespace) (Wt : RowPh → IProp GF) (γ : SrvRaft) (id : w64) (dd : GoString)
    (B : SrvRowsB GF) (KT KP : IProp GF) (w : WalPh) (j : w64) (P : BParams) (W Pk : BNames → IProp GF)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout : GName) (dst dsn : GoString) (is : Ino) (Ds : Data)
    (hdst : dst = child dsn go!"db")
    (hNk : (↑Nk : CoPset) ⊆ (((⊤ : CoPset) \ ↑(dbNs dst)) \ ↑osN) \ ↑osShN) :
    srvFilesLent Nk Wt (srvRowsT id B KT (fun g => srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf g B.Dn))
        (srvRowsP dd B KP (fun g => srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf g B.Dn)) ∗
      srvSnapShot B.γs is Ds ∗ token B.γt1 ∗
      kbStepI (srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf B.γr1 B.Dn) IC ∗ kbSyncI (srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf B.γr1 B.Dn) Out ∗
      savedPredOwn gic DFrac.discard (fun p : Data × Data => IC p.1 p.2) ∗ savedPredOwn gout DFrac.discard Out ∗
      fileAtID dst srvRowShare is B.J (fun i => iprop(Wt ⟨w, .renamed j⟩ ∗ srvSnapShot B.γs i Ds)) ⊢
    newFileM dst false Ds (srvCodeQc Wt ⟨w, .open1 j⟩ B.J) (fun _ => srvOpen1Qc Wt B w j dst) P W Pk
      (.crash (srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf B.γr1 B.Dn) IC Out gic gout B.γt1 rfl (fun _ _ => inferInstance)) := by
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [fileAtID, onFs_none hfs]
    iintro ⟨-, -, -, -, -, -, -, Hf⟩
    iexfalso; iexact Hf
  letI := S; letI := ok; letI := has
  have hfs' : ∃ c, theFs GF = some c := ⟨_, hfs⟩
  have hdb : NameOk go!"db" := by unfold NameOk; decide
  have hsplit : ∀ hh : NamesH, osNames (L := hG.goose_localGS) B.J (.only [go!"db"]) (DFrac.own srvRowShare) hh ⊣⊢
      osNames (L := hG.goose_localGS) B.J (.only [go!"db"]) (DFrac.own Qp.quarter) hh ∗
        osNames (L := hG.goose_localGS) B.J (.only [go!"db"]) (DFrac.own Qp.quarter) hh := by
    intro hh
    rw [srvRowShare_quarters]
    exact osNames_frac (L := hG.goose_localGS) B.J (.only [go!"db"]) Qp.quarter Qp.quarter hh
  have h34 : ∀ hh : NamesH, osNames (L := hG.goose_localGS) B.J (.only [go!"db"]) (DFrac.own Qp.threeQuarters) hh ⊣⊢
      osNames (L := hG.goose_localGS) B.J (.only [go!"db"]) (DFrac.own srvRowShare) hh ∗
        osNames (L := hG.goose_localGS) B.J (.only [go!"db"]) (DFrac.own Qp.quarter) hh := by
    intro hh
    rw [threeQuarters_srvRowShare]
    exact osNames_frac (L := hG.goose_localGS) B.J (.only [go!"db"]) srvRowShare Qp.quarter hh
  have hle : (⟨w, .renamed j⟩ : RowPh) ≤ ⟨w, .open1 j⟩ :=
    ⟨Std.IsPreorder.le_refl w, by simp [BkPh.rank], fun j1 j2 h1 h2 => Option.some.inj (h1.symm.trans h2)⟩
  simp only [newFileM, fileAtID, nameAtFQJD, srvOpen1Qc, srvCodeQc, nameAtFQJ, onFs_some hfs]
  iintro ⟨#Hlent, #Hs, Htok, Hstep, Hsync, Hsv, Hso, ⟨%R, %d, %b, %dq, %qc, %h, %hp, #Hinv, #Hsh, Hp, Hc, Hn, #Hnc⟩, HW, -⟩
  obtain ⟨hpath, hb, hi, hfit⟩ := hp
  have hbdb : b = go!"db" := by
    have h1 := congrArg baseOf (hpath.symm.trans hdst)
    rwa [Fs.baseOf_child' _ _ hb, Fs.baseOf_child' _ _ hdb] at h1
  subst hbdb
  -- code keeps half of the directory's side for the half of the claim the open's closing wand hands back ((P1)'s
  -- treatment), and splits its half of the claim in quarters: the open's part, and the update's
  icases osPathS_dfracHalf R d dq B.J $$ Hp with ⟨Hp, Hp2⟩
  icases (osCallPerm_halves (callKey R d) qc).1 $$ Hc with ⟨Hc, Hc2⟩
  icases (hsplit h).1 $$ Hn with ⟨Hn, Hq⟩
  iunfold srvFilesLent at Hlent
  isplitr
  · ipureintro; trivial
  isplitr [Hstep Hsync Hsv Hso]
  rotate_left
  · iframe Hstep Hsync Hsv Hso
  iexists B.J, go!"db", NameSet.only [go!"db"], h, some Qp.quarter, Qp.threeQuarters
  simp only [bbolt.openFileC, hi, osCrOwn, osCrSplit]
  isplitr
  · ipureintro
    exact ⟨by simp [NameSet.Mem], Qp.quarter_add_threeQuarters, fun J hJ => by simp [hi] at hJ⟩
  isplitl [Hp Hc]
  · iunfold nameDirF
    iexists R, d, dfracHalf dq, qc.half
    iframe Hinv Hsh Hp Hc
    ipureintro; exact ⟨hpath, hb, hfit⟩
  isplitl [Hq]
  · iexact Hq
  isplitr [Hp2 Hc2]
  rotate_left
  · -- after the open: code's quarter from the commit and the open's part join into code's half on the renamed name
    iintro %x %oc
    rcases oc with _ | ⟨y, s, i⟩
    · simp only [osCrOutO, crOut]
      iintro %_ ⟨HW, %h', Hq'⟩ Hout
      icases osNames_agree B.J (.only [go!"db"]) _ _ h' h $$ Hq' Hout with %hh
      subst hh
      ihave Hn := (hsplit h').2 $$ [Hq' Hout]
      · iframe Hq' Hout
      iframe HW
      iexists is, Ds
      iframe Hs
      iexists R, d, go!"db", dfracHalf dq, qc.half, h'
      iframe Hinv Hsh Hp2 Hc2 Hn
      ipureintro; exact ⟨hpath, hb, hi, hfit⟩
    · simp only [osCrOutO, crOut]
      iintro - - ⟨%hc, -⟩
      exact absurd (hi.symm.trans hc.1) (Option.some_ne_none _)
  iapply osAUnc_coiter _ _ _ iprop(osNames B.J (.only [go!"db"]) (DFrac.own Qp.quarter) h ∗
      Wt ⟨w, .renamed j⟩ ∗ token B.γt1)
      ((((⊤ : CoPset) \ ↑(dbNs dst)) \ ↑osN) \ ↑osShN)
    $$ [] [$Hn $HW $Htok]
  iintro !> ⟨Hn, HW, Htok⟩
  unfold osAUncPre
  iintro Hnc0
  -- the rows at `.renamed j`
  imod Hlent $$ %((((⊤ : CoPset) \ ↑(dbNs dst)) \ ↑osN) \ ↑osShN) %(⟨w, .renamed j⟩ : RowPh) %hNk HW Hnc0
    with ⟨Hnc0, HT, #HP, Hcl⟩
  isimp only [srvRowsT, srvBkRowT, onFs_some hfs, bkRenNameHQ] at HT
  icases HT with ⟨HWal, -, ⟨%is', %Ds', %Dl, %Dn, #Hs', Hf0, Hfs, ⟨%h0, Hn0, #Hc0⟩, HK⟩, Hl2, Hv1⟩
  icases srvSnapShot_agree B.γs is is' Ds Ds' $$ [$Hs $Hs'] with %hsa
  obtain ⟨hs1, hs2⟩ := hsa
  subst hs1; subst hs2
  -- the row's half of `db`'s claim joins the update's quarter of code's: the same history
  icases osNames_agree B.J (.only [go!"db"]) _ _ h0 h $$ Hn0 Hn with %hh
  subst hh
  ihave Hn := (h34 h0).2 $$ [Hn Hn0]
  · iframe Hn Hn0
  ihave ⟨HK, HKb⟩ := srvKBWF_top γ B.ρo B.γm B.γf B.γq B.γpf B.γr1 B.Dn _ Ds $$ HK
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ ((((⊤ : CoPset) \ ↑(dbNs dst)) \ ↑osN) \ ↑osShN) \ ↑Nk
    from Std.LawfulSet.empty_subset)) with Hmcl
  imodintro
  isplitl [Hn Hfs HK]
  · iframe Hn HK
    unfold bbolt.fileHoldsMDurCI
    ileft; iexact Hfs
  iframe Hnc0
  isplit
  · -- abort: the rows closed at `.renamed j`, unchanged
    iintro ⟨Hn, Hfs, HK⟩
    -- the settled file back from `fileHoldsMDurCI`: the open payload's data is an image (#88 B7)
    icases srvKBWF_live_ne γ B.ρo B.γm B.γf B.γq B.γpf B.γr1 B.Dn Ds Ds $$ [$HK $Hv1] with ⟨%hDs, HK, Hv1⟩
    ihave Hfs : bbolt.fileHoldsMDurC is Ds $$ [Hfs]
    · unfold bbolt.fileHoldsMDurCI
      icases Hfs with (Hfs | ⟨%h0, -⟩)
      · iexact Hfs
      · exact absurd h0 hDs
    imod Hmcl with -
    ihave HK := HKb $$ HK
    icases (h34 h0).1 $$ Hn with ⟨Hn0, Hn⟩
    imod Hcl $$ %(⟨w, .renamed j⟩ : RowPh) %(Std.IsPreorder.le_refl _) [HWal Hf0 Hfs Hn0 HK Hl2 Hv1] [] with HW
    · isimp only [srvRowsT, srvBkRowT, onFs_some hfs, bkRenNameHQ]
      iframe HWal Hl2 Hv1
      isplitr
      · ipureintro; exact hfs'
      iexists is, Ds, Dl, Dn
      iframe Hs Hf0 Hfs HK
      iexists h0
      iframe Hn0 Hc0
    · iexact HP
    try dsimp only
    imodintro
    iframe Hn HW Htok
  · -- commit: the rows closed at `.open1 j`; the outcome is the renamed name's file `is` (nothing created)
    iintro %x
    rcases x with ⟨_ | ⟨y, s, i⟩, i'⟩
    · simp only [crOut]
      iintro ⟨%hcr, #Hrec, Hn⟩
      have hx : i' = is := by
        simp only [crIno] at hcr
        rw [hi] at hcr
        injection hcr with hcr
        injection hcr with hcr
        exact hcr.symm
      subst hx
      imod Hmcl with -
      icases (h34 h0).1 $$ Hn with ⟨Hn0, Hcode⟩
      icases (lc_split (n := 1) (m := 1)).1 $$ Hl2 with ⟨Hl1, Hl1'⟩
      imod Hcl $$ %(⟨w, .open1 j⟩ : RowPh) %hle [HWal Hn0 Hl1 Hl1' Htok Hv1] [] with HW
      · isimp only [srvRowsT, srvBkRowT, onFs_some hfs, bkNameHQ]
        iframe HWal Hl1 Hl1' Htok Hv1
        isplitr
        · ipureintro; exact hfs'
        iexists i', Ds
        iframe Hs
        iexists h0
        iframe Hn0 Hnc
      · inext
        imodintro
        isimp only [srvRowsP, srvBkRowP, onFs_some hfs] at HP
        isimp only [srvRowsP, srvBkRowP, onFs_some hfs]
        icases HP with ⟨#HWP, #HSh⟩
        iframe HWP HSh
        iexists i', Ds, IC, Out, gic, gout, P, W, Pk
        iframe Hs Hrec
      try dsimp only
      imodintro
      -- code's quarter of the claim, for the open's closing wand
      try simp only [srvCodeQc, onFs_some hfs]
      isplitl [HW]
      · iexact HW
      iexists h0
      iexact Hcode
    · simp only [crOut]
      iintro ⟨-, -, %hc, -⟩
      exact absurd (hi.symm.trans hc.1) (Option.some_ne_none _)

/-- The floored payload's counters (item 3's abort: the settled row keeps them, `srvKBC`). -/
theorem srvKBWF_counters (γ : SrvRaft) (ρo : ReqNames) (γm γf γq γpf γr : GName) (D0 Dl Dn : Data) :
    srvKBWF (GF := GF) γ ρo γm γf γq γpf γr D0 Dl Dn ⊢ srvKBC γm γf γq γpf D0 := by
  unfold srvKBWF srvKBC
  iintro ⟨-, Hc, Hf, Hq, Hpf⟩
  iframe Hc Hf Hq Hpf

open Classical in
/-- **The `.kept` case's `settled → open0` update, lent from the slot's rows** (B4-R R4 step 4, item 3; (T3a), ledger
2026-12-05): the crash-mode file input `newFileM` code passes `OpenBackend` for the kept backend file, from code's
half of `db`'s claim (`nameAtFQJ … srvRowShare B.i0 B.J`, held from the restart's start) and its witness at
`⟨w, .settled⟩`. Its opening opens `srvFilesLent` at `⟨w, .settled⟩`, joins the row's `½` with code's
(`osNames_agree`: the same history), and hands the open the settled file and the payload at `(B.Dn, B.Dn)` (the row's
counters `srvKBC` with its persistent images `bkPayload`, `srvKBWF_open`); an abort closes the rows
unchanged (the counters back, `srvKBWF_counters`). The commit closes them at `⟨w, .open0⟩` with the open's record
(`bkRecAt`, persistent), the row's credits, token and live tokens, and the row's half of the claim with its promise,
and leaves code the witness there. (hNS H7, N4 (b1)) The open takes code's half of the claim in quarters
(`srvCodeQc`): the caller's part `qo = some ¼`, and a quarter the update joins with the row's half (`r = ¾`), whose
commit returns it; the open's closing wand joins the two quarters back into code's half, at the name's file `B.i0` (the
outcome's inode, `crIno`: the name is a file, so the open creates nothing). -/
theorem srvOpen0Lent (Nk : Namespace) (Wt : RowPh → IProp GF) (γ : SrvRaft) (id : w64) (dd : GoString)
    (B : SrvRowsB GF) (w : WalPh) (P : BParams) (W Pk : BNames → IProp GF)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout : GName) (dst dsn : GoString)
    (hdst : dst = child dsn go!"db")
    (hNk : (↑Nk : CoPset) ⊆ (((⊤ : CoPset) \ ↑(dbNs dst)) \ ↑osN) \ ↑osShN) :
    srvFilesLent Nk Wt (srvRowsT id B (srvKBC B.γm B.γf B.γq B.γpf B.Dn) (fun g => srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf g B.Dn))
        (srvRowsP dd B (bkPayload γ B.ρo B.Dn B.Dn) (fun g => srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf g B.Dn)) ∗
      kbStepI (srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf B.γr B.Dn) IC ∗ kbSyncI (srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf B.γr B.Dn) Out ∗
      savedPredOwn gic DFrac.discard (fun p : Data × Data => IC p.1 p.2) ∗ savedPredOwn gout DFrac.discard Out ∗
      onFs (nameAtFQJ dst srvRowShare B.i0 B.J) ∗ Wt ⟨w, .settled⟩ ⊢
    newFileM dst false B.Dn (srvCodeQc Wt ⟨w, .open0⟩ B.J)
      (fun x => iprop(⌜x.2 = B.i0⌝ ∗ Wt ⟨w, .open0⟩ ∗ onFs (nameAtFQJ dst srvRowShare B.i0 B.J))) P W Pk
      (.crash (srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf B.γr B.Dn) IC Out gic gout B.γt rfl (fun _ _ => inferInstance)) := by
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [onFs_none hfs]
    iintro ⟨-, -, -, -, -, Hf, -⟩
    iexfalso; iexact Hf
  letI := S; letI := ok; letI := has
  have hfs' : ∃ c, theFs GF = some c := ⟨_, hfs⟩
  have hdb : NameOk go!"db" := by unfold NameOk; decide
  have hsplit : ∀ hh : NamesH, osNames (L := hG.goose_localGS) B.J (.only [go!"db"]) (DFrac.own srvRowShare) hh ⊣⊢
      osNames (L := hG.goose_localGS) B.J (.only [go!"db"]) (DFrac.own Qp.quarter) hh ∗
        osNames (L := hG.goose_localGS) B.J (.only [go!"db"]) (DFrac.own Qp.quarter) hh := by
    intro hh
    rw [srvRowShare_quarters]
    exact osNames_frac (L := hG.goose_localGS) B.J (.only [go!"db"]) Qp.quarter Qp.quarter hh
  have h34 : ∀ hh : NamesH, osNames (L := hG.goose_localGS) B.J (.only [go!"db"]) (DFrac.own Qp.threeQuarters) hh ⊣⊢
      osNames (L := hG.goose_localGS) B.J (.only [go!"db"]) (DFrac.own srvRowShare) hh ∗
        osNames (L := hG.goose_localGS) B.J (.only [go!"db"]) (DFrac.own Qp.quarter) hh := by
    intro hh
    rw [threeQuarters_srvRowShare]
    exact osNames_frac (L := hG.goose_localGS) B.J (.only [go!"db"]) srvRowShare Qp.quarter hh
  have hle : (⟨w, .settled⟩ : RowPh) ≤ ⟨w, .open0⟩ :=
    ⟨Std.IsPreorder.le_refl w, by simp [BkPh.rank], fun j1 j2 h1 _ => by simp [BkPh.idx] at h1⟩
  simp only [newFileM, nameAtFQJ, srvCodeQc, onFs_some hfs]
  iintro ⟨#Hlent, Hstep, Hsync, Hsv, Hso, ⟨%R, %d, %b, %dq, %qc, %h, %hp, #Hinv, #Hsh, Hp, Hc, Hn⟩, HW⟩
  obtain ⟨hpath, hb, hi, hfit⟩ := hp
  have hbdb : b = go!"db" := by
    have h1 := congrArg baseOf (hpath.symm.trans hdst)
    rwa [Fs.baseOf_child' _ _ hb, Fs.baseOf_child' _ _ hdb] at h1
  subst hbdb
  -- code keeps half of the directory's side (its path and call permission) for the half of the claim the open's
  -- closing wand hands back ((P1)), and splits its half of the claim in quarters: the open's part, and the update's
  icases osPathS_dfracHalf R d dq B.J $$ Hp with ⟨Hp, Hp2⟩
  icases (osCallPerm_halves (callKey R d) qc).1 $$ Hc with ⟨Hc, Hc2⟩
  icases (hsplit h).1 $$ Hn with ⟨Hn, Hq⟩
  iunfold srvFilesLent at Hlent
  isplitr
  · ipureintro; trivial
  isplitr [Hstep Hsync Hsv Hso]
  rotate_left
  · iframe Hstep Hsync Hsv Hso
  iexists B.J, go!"db", NameSet.only [go!"db"], h, some Qp.quarter, Qp.threeQuarters
  simp only [bbolt.openFileC, hi, osCrOwn, osCrSplit]
  isplitr
  · ipureintro
    exact ⟨by simp [NameSet.Mem], Qp.quarter_add_threeQuarters, fun J hJ => by simp [hi] at hJ⟩
  isplitl [Hp Hc]
  · iunfold nameDirF
    iexists R, d, dfracHalf dq, qc.half
    iframe Hinv Hsh Hp Hc
    ipureintro; exact ⟨hpath, hb, hfit⟩
  isplitl [Hq]
  · iexact Hq
  isplitr [Hp2 Hc2]
  rotate_left
  · -- after the open: code's quarter from the commit and the open's part join into code's half at the name's file
    iintro %x %oc
    rcases oc with _ | ⟨y, s, i⟩
    · simp only [osCrOutO, crOut]
      iintro %hcr ⟨HW, %h', Hq'⟩ Hout
      have hx : x.2 = B.i0 := by
        simp only [crIno] at hcr
        rw [hi] at hcr
        injection hcr with hcr
        injection hcr with hcr
        exact hcr.symm
      icases osNames_agree B.J (.only [go!"db"]) _ _ h' h $$ Hq' Hout with %hh
      subst hh
      ihave Hn := (hsplit h').2 $$ [Hq' Hout]
      · iframe Hq' Hout
      isplitr
      · ipureintro; exact hx
      iframe HW
      iexists R, d, go!"db", dfracHalf dq, qc.half, h'
      iframe Hinv Hsh Hp2 Hc2 Hn
      ipureintro; exact ⟨hpath, hb, hi, hfit⟩
    · simp only [osCrOutO, crOut]
      iintro - - ⟨%hc, -⟩
      exact absurd (hi.symm.trans hc.1) (Option.some_ne_none _)
  iapply osAUnc_coiter _ _ _ iprop(osNames B.J (.only [go!"db"]) (DFrac.own Qp.quarter) h ∗ Wt ⟨w, .settled⟩)
      ((((⊤ : CoPset) \ ↑(dbNs dst)) \ ↑osN) \ ↑osShN)
    $$ [] [$Hn $HW]
  iintro !> ⟨Hn, HW⟩
  unfold osAUncPre
  iintro Hnc0
  -- the rows at `.settled`
  imod Hlent $$ %((((⊤ : CoPset) \ ↑(dbNs dst)) \ ↑osN) \ ↑osShN) %(⟨w, .settled⟩ : RowPh) %hNk HW Hnc0
    with ⟨Hnc0, HT, #HP, Hcl⟩
  isimp only [srvRowsT, srvBkRowT, onFs_some hfs, bkNameHQ] at HT
  icases HT with ⟨HWal, -, Hf0, ⟨%h0, Hn0, #Hc0⟩, HKC, Hl1, Hl2, Htok, Hv, Hv1, Hpend⟩
  -- the row's half of `db`'s claim joins the update's quarter of code's: the same history
  icases osNames_agree B.J (.only [go!"db"]) _ _ h0 h $$ Hn0 Hn with %hh
  subst hh
  ihave Hn := (h34 h0).2 $$ [Hn Hn0]
  · iframe Hn Hn0
  -- the payload at `(B.Dn, B.Dn)`: the row's counters and its persistent images
  have hKPt : Timeless (bkPayload (GF := GF) γ B.ρo B.Dn B.Dn) := by unfold bkPayload; infer_instance
  ihave HKP : ▷ □ bkPayload γ B.ρo B.Dn B.Dn $$ []
  · isimp only [srvRowsP, srvBkRowP, onFs_some hfs] at HP
    icases HP with ⟨-, -, HKP⟩
    iexact HKP
  icases HKP with >#HKP
  ihave HK := srvKBWF_open γ B.ρo B.γm B.γf B.γq B.γpf B.γr B.Dn $$ [HKC]
  · iframe HKP HKC
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ ((((⊤ : CoPset) \ ↑(dbNs dst)) \ ↑osN) \ ↑osShN) \ ↑Nk
    from Std.LawfulSet.empty_subset)) with Hmcl
  imodintro
  isplitl [Hn Hf0 HK]
  · iframe Hn HK
    unfold bbolt.fileHoldsMDurCI
    ileft; iexact Hf0
  iframe Hnc0
  isplit
  · -- abort: the rows closed at `.settled`, unchanged
    iintro ⟨Hn, Hf0, HK⟩
    -- the settled file back from `fileHoldsMDurCI`: the row's data is an image (`bkPayload`, #88 B7)
    ihave Hf0 : bbolt.fileHoldsMDurC B.i0 B.Dn $$ [Hf0]
    · unfold bbolt.fileHoldsMDurCI
      icases Hf0 with (Hf0 | ⟨%h0, -⟩)
      · iexact Hf0
      · iexfalso
        unfold bkPayload
        icases HKP with ⟨#HI, -⟩
        iapply bkImgAny_not_fresh γ B.ρo B.Dn (Or.inl h0) $$ HI
    imod Hmcl with -
    ihave HKC := srvKBWF_counters γ B.ρo B.γm B.γf B.γq B.γpf B.γr B.Dn B.Dn B.Dn $$ HK
    icases (h34 h0).1 $$ Hn with ⟨Hn0, Hn⟩
    imod Hcl $$ %(⟨w, .settled⟩ : RowPh) %(Std.IsPreorder.le_refl _)
      [HWal Hf0 Hn0 HKC Hl1 Hl2 Htok Hv Hv1 Hpend] [] with HW
    · isimp only [srvRowsT, srvBkRowT, onFs_some hfs, bkNameHQ]
      iframe HWal Hf0 HKC Hl1 Hl2 Htok Hv Hv1 Hpend
      isplitr
      · ipureintro; exact hfs'
      iexists h0
      iframe Hn0 Hc0
    · iexact HP
    try dsimp only
    imodintro
    iframe Hn HW
  · -- commit: the rows closed at `.open0`; the outcome is the name's file (the name is a file: nothing created)
    iintro %x
    rcases x with ⟨_ | ⟨y, s, i⟩, i'⟩
    · simp only [crOut]
      iintro ⟨%hcr, #Hrec, Hn⟩
      have hx : i' = B.i0 := by
        simp only [crIno] at hcr
        rw [hi] at hcr
        injection hcr with hcr
        injection hcr with hcr
        exact hcr.symm
      subst hx
      imod Hmcl with -
      icases (h34 h0).1 $$ Hn with ⟨Hn0, Hcode⟩
      imod Hcl $$ %(⟨w, .open0⟩ : RowPh) %hle [HWal Hn0 Hl1 Hl2 Htok Hv Hv1 Hpend] [] with HW
      · isimp only [srvRowsT, srvBkRowT, onFs_some hfs, bkNameHQ]
        iframe HWal Hl1 Hl2 Htok Hv Hv1 Hpend
        isplitr
        · ipureintro; exact hfs'
        iexists h0
        iframe Hn0 Hc0
      · inext
        imodintro
        isimp only [srvRowsP, srvBkRowP, onFs_some hfs] at HP
        isimp only [srvRowsP, srvBkRowP, onFs_some hfs]
        icases HP with ⟨#HWP, #HSh, -⟩
        iframe HWP HSh
        iexists IC, Out, gic, gout, P, W, Pk
        iexact Hrec
      try dsimp only
      imodintro
      -- code's quarter of the claim, for the open's closing wand
      try simp only [srvCodeQc, onFs_some hfs]
      isplitl [HW]
      · iexact HW
      iexists h0
      iexact Hcode
    · simp only [crOut]
      iintro ⟨-, -, %hc, -⟩
      exact absurd (hi.symm.trans hc.1) (Option.some_ne_none _)

/-! ### Task 4's wiring pieces (B4-R R4, 2026-12-05): the `.recover` bundle's lent parts and (T3a)'s code half -/

/-- **The `.recover` index premise** (item 3): `srvRenStepLent`'s `metaIdxOf B.Dn ≤ metaIdxOf Ds`, from the caller's
`View` (`metaIdxOf Dn = c`, the old backend's stored index), the snapshot file's meta keys (`metaIdxOf Ds = jx`, the
snapshot's index) and `RecoverSnapshotBackend.spec`'s recovery branch (`uint.Z c < uint.Z jx`). -/
theorem srvRecIdx (Dn Ds : Data) (c jx : w64) (hc : metaIdxOf Dn = c) (hj : metaIdxOf Ds = jx)
    (hlt : uint.Z c < uint.Z jx) : uint.nat (metaIdxOf Dn) ≤ uint.nat (metaIdxOf Ds) := by
  subst hc hj; word

/-- **The `.recover` case's `open0 → stopped` step** (task 4): a ghost step through `srvFilesLent` (code's witness at
`⟨w, .open0⟩` and the generation's `notCrashed`, e.g. by `wp_notCrashed_acc` after the old backend's crash-mode
`Close`) that moves the rows' phase, their contents unchanged (the two phases' rows are the same text: the file and
payload stay in the old record's commit invariant, whose stopped side `Close` reaches, `srvBkRow_stopped`). -/
theorem srvStopLent (Nk : Namespace) (Wt : RowPh → IProp GF) (id : w64) (dd : GoString) (B : SrvRowsB GF)
    (KT KP : IProp GF) (KB : GName → Data → Data → IProp GF) (w : WalPh) (E : CoPset) (hE : (↑Nk : CoPset) ⊆ E) :
    srvFilesLent Nk Wt (srvRowsT id B KT KB) (srvRowsP dd B KP KB) ∗ Wt ⟨w, .open0⟩ ∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ⊢
    |={E}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Wt ⟨w, .stopped⟩ := by
  iintro ⟨#Hlent, HW, Hnc⟩
  iunfold srvFilesLent at Hlent
  imod Hlent $$ %E %(⟨w, .open0⟩ : RowPh) %hE HW Hnc with ⟨Hnc, HT, #HP, Hcl⟩
  have hle : (⟨w, .open0⟩ : RowPh) ≤ ⟨w, .stopped⟩ :=
    ⟨Std.IsPreorder.le_refl w, by simp [BkPh.rank], fun j1 j2 h1 _ => by simp [BkPh.idx] at h1⟩
  imod Hcl $$ %(⟨w, .stopped⟩ : RowPh) %hle [HT] [] with HW
  · isimp only [srvRowsT, srvBkRowT] at HT
    isimp only [srvRowsT, srvBkRowT]
    iexact HT
  · inext
    imodintro
    isimp only [srvRowsP, srvBkRowP] at HP
    isimp only [srvRowsP, srvBkRowP]
    iexact HP
  imodintro
  iframe Hnc HW

open Classical in
/-- **The `.recover` bundle's lent parts** (task 4): what code passes `RecoverSnapshotBackend`'s recovery wand
(`rsbRecPreM`'s update and continuation) in crash mode, from the slot's rows (`srvFilesLent`), the old backend's commit
invariant (`cmtInvKc γo … B.i0`, from its crash-mode open), the snapshot's certificate, code's witness at
`⟨w, .stopped⟩`, the snapshot backend's crashed-side token `token B.γt1` and its certificate predicate's name `gic`
(`srvICF … B.γr1 B.Dn`; d6 (C): its sync output's name `gout`, `monoNatLbOwn B.γpf`, and the stored index's lower bound at
the snapshot's index, which the rename takes), with the index premise discharged by `srvRecIdx` from the recovery branch's facts:
* the update at the rename (`srvRenStepLent`), given `Close`'s `recClosed γo` (`recClosedM γo (some B.i0)`);
* the continuation at the renamed inode `is` (`srvOpen1Lent`, its `kbStepI` by `srvKBWF_step`, the shot
  `srvSnapShot B.γs is Ds` read from the renamed name's file part): the crash-mode open's file input **at the mode of
  `is`** (`.crash is …`), i.e. `rsbRecPreM`'s continuation at the mode family `fun is => .crash is (srvKBWF … B.γr1 B.Dn)
  (srvICF …) gic B.γt1 …` ((M1), coordinator-E #50 7447471832: the three specs take `bm : Fs.Ino → BMode`, since code
  learns `is` only inside the call, `snapHeld` hiding it). -/
theorem srvRecLent (Nk : Namespace) (hNk : (↑Nk : CoPset) ⊆ osAuMask)
    (hcmt : (↑cmtN : CoPset) ⊆ osAuMask \ ↑Nk)
    (Wt : RowPh → IProp GF) (γ : SrvRaft) (id : w64) (dd : GoString) (B : SrvRowsB GF) (KT KP : IProp GF)
    (w : WalPh) (j : w64) (γo : BNames) (P0 : BParams) (W0 Pk0 : IProp GF) (IC0 : Data → Data → IProp GF)
    (Out0 : Data → IProp GF) (gic0 gout0 : GName)
    (γd : DBNames) (src dst dsn : GoString) (Ds : Data) (c jx : w64) (nf : Bool)
    (P : BParams) (W Pk : BNames → IProp GF) (gic gout : GName)
    (hdst : dst = child dsn go!"db")
    (hNk1 : (↑Nk : CoPset) ⊆ (((⊤ : CoPset) \ ↑(dbNs dst)) \ ↑osN) \ ↑osShN)
    (hnf : nf = false) (hc : metaIdxOf B.Dn = c) (hj : metaIdxOf Ds = jx) (hlt : uint.Z c < uint.Z jx) :
    srvFilesLent Nk Wt (srvRowsT id B KT (fun g => srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf g B.Dn))
        (srvRowsP dd B KP (fun g => srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf g B.Dn)) ∗
      cmtInvKc γo P0 W0 Pk0 B.i0 (srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf B.γr B.Dn) IC0 Out0 gic0 gout0 B.γt ∗
      □ bkImgAny γ B.ρo Ds ∗ monoNatLbOwn B.γq (uint.nat (metaIdxOf Ds)) ∗ Wt ⟨w, .stopped⟩ ∗ token B.γt1 ∗
      savedPredOwn gic DFrac.discard (fun p : Data × Data => srvICF γ B.ρo B.γr1 B.γq B.Dn p.1 p.2) ∗
      savedPredOwn gout DFrac.discard (fun D : Data => monoNatLbOwn B.γpf (uint.nat (metaIdxOf D))) ⊢
    (recClosed γo -∗
      renStep src dst γd none (some srvRowShare) B.J (fun i => onFs (bbolt.fileHoldsMDurS i Ds))
        (fun is => iprop(Wt ⟨w, .renamed j⟩ ∗ srvSnapShot B.γs is Ds))) ∗
    (∀ is : Fs.Ino, fileAtID dst srvRowShare is B.J (fun i => iprop(Wt ⟨w, .renamed j⟩ ∗ srvSnapShot B.γs i Ds)) -∗
      renamedDur src dst -∗
      newFileM dst nf Ds (srvCodeQc Wt ⟨w, .open1 j⟩ B.J) (fun _ => srvOpen1Qc Wt B w j dst) P W Pk
        (.crash (srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf B.γr1 B.Dn) (fun Dn S => srvICF γ B.ρo B.γr1 B.γq B.Dn Dn S)
          (fun D => monoNatLbOwn B.γpf (uint.nat (metaIdxOf D))) gic gout B.γt1 rfl (fun _ _ => inferInstance))) := by
  subst hnf
  have hI := srvRecIdx B.Dn Ds c jx hc hj hlt
  iintro ⟨#Hlent, #Hinv, #HI, #HqS, HW, Htok, #Hsv, #Hso⟩
  isplitl [HW]
  · iintro #Hrc
    iapply srvRenStepLent Nk hNk hcmt Wt γ id dd B KT KP w j γo P0 W0 Pk0 IC0 Out0 gic0 gout0 γd src dst dsn Ds hdst
    iframe Hlent Hinv Hrc HI HqS HW
    ipureintro; exact hI
  iintro %is Hf -
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [fileAtID, onFs_none hfs]
    iexfalso; iexact Hf
  letI := S; letI := ok; letI := has
  ihave #Hstep := srvKBWF_step (GF := GF) γ B.ρo B.γm B.γf B.γq B.γpf B.γr1 B.Dn
  ihave #Hsync := srvKBWF_sync (GF := GF) γ B.ρo B.γm B.γf B.γq B.γpf B.γr1 B.Dn
  have hF : fileAtID (GF := GF) dst srvRowShare is B.J
      (fun i => iprop(Wt ⟨w, .renamed j⟩ ∗ srvSnapShot B.γs i Ds)) ⊢
      fileAtID dst srvRowShare is B.J (fun i => iprop(Wt ⟨w, .renamed j⟩ ∗ srvSnapShot B.γs i Ds)) ∗
        srvSnapShot B.γs is Ds := by
    simp only [fileAtID, onFs_some hfs]
    iintro ⟨Hn, HW, #Hs⟩
    iframe Hn HW Hs
  ihave ⟨Hf, #Hs⟩ := hF $$ Hf
  iapply srvOpen1Lent Nk Wt γ id dd B KT KP w j P W Pk (fun Dn S => srvICF γ B.ρo B.γr1 B.γq B.Dn Dn S)
    (fun D => monoNatLbOwn B.γpf (uint.nat (metaIdxOf D)))
    gic gout dst dsn is Ds hdst hNk1
  iframe Hlent Hs Htok Hstep Hsync Hsv Hso Hf

open Classical in
/-- **Code's half of `db`'s claim, minted** ((T3a), task 4): where the slot's rows are formed at `RowPh.init`, the
image's whole claim on `db` with its crash promise (`bkNameH J i0`, `bkImgRow`'s) and code's directory side of the
backend path (`nameDirF dst J db`: the snapshot directory's path and a share of its call permission) give the settled
row's share (`bkNameHQ … srvRowShare`) and code's half `nameAtFQJ dst srvRowShare i0 J`, which `srvOpen0Lent` takes.
That the claim names `i0` now (`nameAtFQJ`'s `h.cur !! db`) is the promise read at a crash keeping every entry
(`CrashLeaves` at `K := True`) through the claim's coherence (`osNames_histCoh`). -/
theorem bkNameH_split (dst : GoString) (J i0 : Fs.Ino) (E : CoPset) (hE : (↑osShN : CoPset) ⊆ E) :
    onFs (GF := GF) (nameDirF dst J go!"db") ∗ onFs (bkNameH J i0) ⊢
      |={E}=> onFs (bkNameHQ J i0 srvRowShare) ∗ onFs (nameAtFQJ dst srvRowShare i0 J) := by
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [onFs_none hfs]
    iintro ⟨H, -⟩
    iexfalso; iexact H
  letI := S; letI := ok; letI := has
  have hsplit : ∀ hh : NamesH, osNames (L := hG.goose_localGS) J (.only [go!"db"]) (DFrac.own 1) hh ⊣⊢
      osNames (L := hG.goose_localGS) J (.only [go!"db"]) (DFrac.own srvRowShare) hh ∗
        osNames (L := hG.goose_localGS) J (.only [go!"db"]) (DFrac.own srvRowShare) hh := by
    intro hh
    have hf := osNames_frac (L := hG.goose_localGS) J (.only [go!"db"]) srvRowShare srvRowShare hh
    unfold srvRowShare at hf ⊢
    rwa [Qp.half_add_half] at hf
  simp only [onFs_some hfs]
  iintro ⟨Hd, Hn⟩
  iunfold nameDirF at Hd
  icases Hd with ⟨%R, %d, %dq, %qc, %hp, #Hinv, #Hsh, Hp, Hc⟩
  iunfold bkNameH at Hn
  icases Hn with ⟨%h, Hn, #Hnc⟩
  imod osNames_histCoh R J (.only [go!"db"]) (DFrac.own 1) h hE $$ Hsh Hn with ⟨Hn, %hcoh⟩
  ihave #Hnc' := Hnc
  iunfold nameCrash at Hnc'
  icases Hnc' with ⟨%n, -, %hcl⟩
  have hcur : h.cur !! go!"db" = some (.file i0) := by
    have h1 := hcl (fun _ => True) (fun _ _ _ => trivial)
    rw [hcoh.2 (fun _ => True) (fun _ _ => trivial) go!"db" (by simp [NameSet.Mem])] at h1
    exact h1
  icases (hsplit h).1 $$ Hn with ⟨Hn1, Hn2⟩
  imodintro
  isplitl [Hn1]
  · iunfold bkNameHQ
    iexists h
    iframe Hn1 Hnc
  · iunfold nameAtFQJ
    iexists R, d, go!"db", dq, qc, h
    iframe Hinv Hsh Hp Hc Hn2
    ipureintro
    obtain ⟨h1, h2, h3⟩ := hp
    exact ⟨h1, h2, hcur, h3⟩

open Classical in
/-- **The settled row and code's half, from the image's backend row** ((T3a), task 4): at the rows' forming
(`RowPh.init`), the image's `bkImgRow` (the whole claim on `db`), code's directory side of the backend path, and the
row's other contents give the settled row (`srvBkRowT … .settled`, the claim at the rows' share), the shared mode for
its persistent part (`srvBkRowP … .settled`'s), and code's half (`bkNameH_split`). -/
theorem srvBkRow_init (B : SrvRowsB GF) (KT : IProp GF) (KB : GName → Data → Data → IProp GF) (dst : GoString)
    (E : CoPset) (hE : (↑osShN : CoPset) ⊆ E) :
    bkImgRow B.a.R B.J B.i0 B.Dn ∗ onFs (nameDirF dst B.J go!"db") ∗ KT ∗ £ 1 ∗ £ 1 ∗ token B.γt ∗
      srvLive B.γr ∗ srvLive B.γr1 ∗ srvSnapPending B.γs ⊢
    |={E}=> srvBkRowT B KT KB .settled ∗ onFs (osSharedInv B.a.R) ∗
      onFs (nameAtFQJ dst srvRowShare B.i0 B.J) := by
  iintro ⟨Hrow, Hd, HT, Hl1, Hl2, Ht, Hv, Hv1, Hp⟩
  iunfold bkImgRow at Hrow
  icases Hrow with ⟨%hfs, Hf, Hn⟩
  obtain ⟨c, hc⟩ := hfs
  have hn : onFs (GF := GF) (bkNameF B.a.R B.J B.i0) ⊣⊢ onFs (osSharedInv B.a.R) ∗ onFs (bkNameH B.J B.i0) := by
    simp only [onFs_some hc, bkNameF, bkNameH]
    exact .rfl
  icases hn.1 $$ Hn with ⟨Hsh, Hn⟩
  imod bkNameH_split dst B.J B.i0 E hE $$ [$Hd $Hn] with ⟨Hn, Hc⟩
  imodintro
  iframe Hsh Hc
  simp only [srvBkRowT]
  iframe Hf Hn HT Hl1 Hl2 Ht Hv Hv1 Hp
  ipureintro; exact ⟨c, hc⟩

end renStepLent

end crashK
end EtcdGrove
end Perennial

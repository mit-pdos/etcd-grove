/- Lean-first (no Rocq counterpart).

(D10, H7-D10e 2026-12-09, ledger "D10") **Witnesses of the data client's laws at the member's payload.** `DataCl.KBpre`
(`DataRep.lean`: before `wal.Create`, the payload's data are pre-images) at the member's payload `srvKBF k` with
`KBnone := dghostVar k.γc (own 1) none` (`wal.Create`'s one-shot unshot, `srvCreateTie`'s `blank = false` arm): the
unshot `γc` refutes `srvKBF`'s two `γc`-shot branches, leaving its pre-image branch (`srvKBF_tie_dbLeft`'s argument,
`MemberBackendF0I.lean`). (D10 R1, H7-D10e 2026-12-09) The witness of the generalized payload move `dataKBRen` (form B,
`kbRenB`, `DataRestartOpen.lean`) at the member's payload `srvKB k`, from an image certificate of the renamed data
(`srvKB_kbRenB`). (M5kb, 2026-12-10) `DataCl.KBord` at the member's payload `srvKBF k` with `idx := uint.nat ∘
metaIdxOf` (`srvKBF_KBordCl`, from `srvKBF`'s ordered arms, `BackendKeep.lean`). (H7-lend2 2026-12-09, ledger
"`DataCl.hImgT`") `DataCl.hImgT` at `srvImageM` (`srvImageM_timelessW`). Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.BackendKeep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestartOpen

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bkImage

open Iris Iris.BI Iris.ProofMode Fs backend go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section witness
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (D10) **`DataCl.KBpre` at the member's payload**: with `wal.Create`'s one-shot `γc` unshot (whole, at `none`),
`srvKBF k D D` is at a pre-image (`bkPreImage D`: `∅` or the meta bucket alone). -/
theorem srvKBF_KBpre (k : SrvKN GF) (D : Data) :
    srvKBF k D D ∗ dghostVar k.γc (DFrac.own 1) (none : Option SrvOpenKeyT) ⊢ ⌜bkPreImage D⌝ := by
  unfold srvKBF
  iintro ⟨HK, Hc⟩
  icases HK with (⟨⟨%key, #Hk⟩, -⟩ | ⟨-, (%hp | ⟨⟨%key, #Hk⟩, -⟩)⟩)
  · ihave %he := dghostVar_agree k.γc _ _ _ _ $$ Hc Hk
    cases he
  · ipureintro; exact hp.1
  · ihave %he := dghostVar_agree k.γc _ _ _ _ $$ Hc Hk
    cases he

/-- (M5kb, 2026-12-10) **`DataCl.KBord` at the member's payload** (`KBc := srvKBF k`, `idx := uint.nat ∘ metaIdxOf`):
`srvKBF_KBord`, in the law's form. -/
theorem srvKBF_KBordCl (k : SrvKN GF) (Dl Dc : Data) :
    srvKBF k Dl Dc ⊢ ⌜(fun D => uint.nat (metaIdxOf D)) Dl ≤ (fun D => uint.nat (metaIdxOf D)) Dc ∧
      (Robust.dbLive Dl → Robust.dbLive Dc)⌝ :=
  srvKBF_KBord k Dl Dc

/-- (H7-lend2 2026-12-09, ledger "`DataCl.hImgT`") **`DataCl.hImgT` at the member's image certificate**: `srvImageM γ`
is timeless, by unfolding to its pieces and the instances they already have: pure facts, `srvRLogLb`
(`srvRLogLb_timeless`), `mvcc.api.mvccImage` (`mvccImage_timeless`) and `isCommittedLogLb` (raft's API). -/
theorem srvImageM_timelessW [raftAsm : go_etcd_io.raft.v3.Assumptions] (γ : SrvRaft) :
    ∀ (i : w64) (D : Data), Timeless (srvImageM (GF := GF) γ i D) := by
  intro i D
  unfold srvImageM srvImageOn dbImageOn srvCIPair
  infer_instance

open Classical in
/-- (D10 R1) **`dataKBRen`'s form B at the member's payload** (`kbRenB (srvKB k) metaIdxOf Ds`): from the image
certificate of the renamed data `Ds` (an image, with the stored index's lower bound at its index, `srvICK`'s parts),
the payload at any pair `(Dl, Dn)` with `idx Dn ≤ idx Ds` moves to the pair naming `Ds` (`srvKB_step` at the
certificate `srvICK k Dn Ds`: the index bound is what the commit's certificate carries). -/
theorem srvKB_kbRenB (k : SrvKN GF) (Ds : Data) :
    □ bkImgAny k.γ k.ρo Ds ∗ monoNatLbOwn k.γq (uint.nat (metaIdxOf Ds)) ⊢
      Robust.kbRenB (srvKB k) (fun D => uint.nat (metaIdxOf D)) Ds := by
  iintro ⟨#HS, #HqS⟩
  unfold Robust.kbRenB
  imodintro
  iintro %Dl %Dn %hS HK
  have hS' : uint.nat (metaIdxOf Dn) ≤ uint.nat (metaIdxOf Ds) := hS
  unfold srvKB bkPayload
  icases HK with ⟨⟨#Hl, #Hn⟩, ⟨%c, Ha, %hc⟩, ⟨%γf, %f, %hsd, Hfa, %hf⟩, ⟨#Hql, #Hqn⟩, ⟨%pf, Hpa, %hpf⟩⟩
  imodintro
  by_cases hSn : Ds = Dn
  · subst hSn
    simp only [↓reduceIte]
    iframe Hl Hn Hql Hqn
    isplitl [Ha]
    · iexists c; iframe Ha; ipureintro; exact hc
    isplitl [Hfa]
    · iexists γf, f; iframe Hfa; ipureintro; exact ⟨hsd, hf⟩
    · iexists pf; iframe Hpa; ipureintro; exact hpf
  · simp only [hSn, ↓reduceIte]
    iframe Hn HS Hqn HqS
    isplitl [Ha]
    · iexists c; iframe Ha; ipureintro; omega
    isplitl [Hfa]
    · iexists γf, f; iframe Hfa; ipureintro; exact ⟨hsd, by omega, by omega⟩
    · iexists pf; iframe Hpa; ipureintro; omega

/-- (T+B1, H7-D10e 2026-12-09) **`dataRecLaw`'s `hIM` at the member's index reader** (`metaIdxOf`, `dataClAt`'s second
conjunct): data holding the meta keys `m` has `metaIdxOf` `m.1` (`metaIdxOf_encMeta`). -/
theorem idxMeta_of_metaIdxOf (idx : Data → Nat) (hx : ∀ D : Data, idx D = uint.nat (metaIdxOf D)) :
    ∀ (D : Data) (m : MetaCI), metaIs D m → idx D = uint.nat m.1 := by
  intro D m hm
  rw [hx D, metaIdxOf_encMeta hm.1]

end witness

end bkImage
end EtcdGrove
end Perennial

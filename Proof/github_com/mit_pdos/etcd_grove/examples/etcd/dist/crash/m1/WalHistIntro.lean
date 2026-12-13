/- Lean-first (no Rocq counterpart).

**The opened WAL's history at `Create`** (milestone 1, row C5; d4 hSC, 2026-12-11): the introduction law of the sealed
`walHistH` (`Proof/go_etcd_io/etcd/server/v3/storage/WalRecsH.lean`) at a blank WAL, which the unborn store uses at
`Create`'s end (`wal.go:279-283`) to move to its open representation. It unfolds the sealed definition (`import all`;
the storage package has no API list), and states nothing about it but its body.

Defs tier: one lemma. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecsH
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeep
import all Proof.go_etcd_io.etcd.server.v3.storage.WalRecsH

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel
namespace WalU

open Iris Iris.BI Iris.ProofMode

section intro
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A blank WAL's history is empty** (`walHistH`'s introduction at a durable state with no `Save`, `walNoSaveD`): the
WAL's disk at its incarnation, its name durable, the history's authority at the (empty) history. -/
theorem walHistH_blank (h : WalH GF) (d : WalDur) (hd : walNoSaveD d) (hm : d.metadata = h.md) :
    (letI := h.W; iprop(WalFs.walDiskAtI h.dir h.γ.inc d ∗ WalFs.walNamed h.dir h.γ.inc)) ∗
      monoListAuthOwn h.γh 1 d.H ⊢ walHistH h [] true := by
  letI := h.W
  iintro ⟨⟨Hd, #Hn⟩, Ha⟩
  unfold walHistH
  iexists d
  iframe Hd Ha Hn
  obtain ⟨hH, hc, -, hs, hp⟩ := hd
  ipureintro
  refine ⟨hm, hs, fun _ => ?_, ?_, hc, hp⟩
  · rw [hH]; unfold walEntsSized; simp
  · rw [hH]; rfl

/-- **`walHistH` reads only the WAL's area, incarnation, history authority and metadata** (not the shared handle's
names `γ.γ`, `γ.γl`, nor the handle `w`): the lend (`bootstrap.go:677-681`) hands raft the store's history at the
handle's record. -/
theorem walHistH_congr (h h' : WalH GF) (Hs : WalHist) (b : Bool) (hA : h'.toWalA = h.toWalA)
    (hi : h'.γ.inc = h.γ.inc) (hg : h'.γh = h.γh) (hm : h'.md = h.md) :
    walHistH h Hs b ⊢ walHistH h' Hs b := by
  obtain ⟨A, inj, w, γ, md, γh⟩ := h
  obtain ⟨A', inj', w', γ', md', γh'⟩ := h'
  simp only at hA hi hg hm
  subst hA hg hm
  unfold walHistH
  simp only
  rw [hi]

end intro

end WalU
end Skel
end etcd_dist
end EtcdGrove
end Perennial

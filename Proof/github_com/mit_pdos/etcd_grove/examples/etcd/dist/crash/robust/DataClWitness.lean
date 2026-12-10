/- Lean-first (no Rocq counterpart).

(D10, H7-D10e 2026-12-09, ledger "D10") **Witnesses of the data client's laws at the member's payload.** `DataCl.KBpre`
(`DataRep.lean`: before `wal.Create`, the payload's data are pre-images) at the member's payload `srvKBF k` with
`KBnone := dghostVar k.γc (own 1) none` (`wal.Create`'s one-shot unshot, `srvCreateTie`'s `blank = false` arm): the
unshot `γc` refutes `srvKBF`'s two `γc`-shot branches, leaving its pre-image branch (`srvKBF_tie_dbLeft`'s argument,
`MemberBackendF0I.lean`). Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.BackendKeep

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

end witness

end bkImage
end EtcdGrove
end Perennial

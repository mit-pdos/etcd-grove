/- Lean-first (no Rocq counterpart).

**`Serve_dist.spec` from its two halves** (#84 part 2, step C, 2026-12-05): `Serve_dist.specOff` (auth off, with
`leasePeersOk`) and `Serve_dist.specOn` (auth on) give `Serve_dist.spec` under `leasePeersOk`. What links the
auth-off theorem `Serve_dist.wp_proofOff` in once its hypotheses are proved, with the auth-on half the axiom: the
callers of `Serve_dist.spec` then take `leasePeersOk` from the top level's `EtcdEnv.leasePeers`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeDist

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section split
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem Serve_dist.spec_of_split (hlp : leasePeersOk) (hOn : Serve_dist.specOn (GF := GF) (hG := hG))
    (hOff : Serve_dist.specOff (GF := GF) (hG := hG)) : Serve_dist.spec (GF := GF) (hG := hG) := by
  intro _ _ π s a ρ E₀ lg γn mid Γ wl Hau
  cases hA : Γ.auth
  · wp_start_folded as Hpre
    icases Hpre with ⟨Hz, %Hp, %HlrT, Hm, #Hpin, Ha⟩
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := Hp
    ihave #Hpin' : kvWlIsM Γ.auth Γ.kv wl $$ []
    · rw [hA]; iexact Hpin
    iapply (hOff s a ρ E₀ lg γn mid Γ wl hA hlp) $$ [Hz Hm Ha]
    · iframe Hpkg Hz Ha Hpin'
      isplitr
      · ipureintro; exact ⟨h1, h2, h3, h4, h5⟩
      isplitr; · ipureintro; exact HlrT
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexact Hm
    iintro !> %err -
    iapply HΦ
    ipureintro; trivial
  · wp_start_folded as Hpre
    icases Hpre with ⟨Hz, %Hp, %HlrT, Hm, #Hpin, Ha⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Hp
    have h6' : ρ.rd.kv.hist = Γ.kv.hist := by
      rcases h6 with h | h
      · exact absurd h (by decide)
      · exact h
    ihave #Hpin' : kvWlIsM Γ.auth Γ.kv wl $$ []
    · rw [hA]; iexact Hpin
    iapply (hOn s a ρ E₀ lg γn mid Γ wl hA (Hau hA)) $$ [Hz Hm Ha]
    · iframe Hpkg Hz Ha Hpin'
      isplitr
      · ipureintro; exact ⟨h1, h2, h3, h4, h5, h6'⟩
      isplitr; · ipureintro; exact HlrT
      simp only [↓reduceIte]
      iexact Hm
    iintro !> %err -
    iapply HΦ
    ipureintro; trivial

end split

end etcd_dist
end EtcdGrove
end Perennial

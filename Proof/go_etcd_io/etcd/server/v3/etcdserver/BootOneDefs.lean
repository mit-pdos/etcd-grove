/-
**`bootstrap.spec` implies its one-member restriction** (2026-11-24; `Spec/.../etcdserver/bootstrapOne.lean`):
`bootstrap.specOne` is `bootstrap.spec` under two more premises (which make `bootstrap.spec`'s `bootNetOk` hold: hNS H7,
N5), so it is no stronger, and the interim
axiom `bootstrap.wp_proofOne` retires into `bootstrap.specOne_of_spec` of #34's linked result. A defs
module (it imports the two specs only). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapOne

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section weaken
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- **`bootstrap.specRd` at every read mode gives `bootstrap.specOne`** (which quantifies over the mode): the latter is
the former under two more premises. (#34, 2026-12-28) `bootstrap.spec` is proved at `true` only. -/
theorem bootstrap.specOne_of_spec (h : ∀ rd, bootstrap.specRd (GF := GF) (hG := hG) rd) :
    bootstrap.specOne (GF := GF) (hG := hG) := by
  intro _ i1 i2 cfg U γ N Lk Ir rd hone _ hnf hidr hune hU hfips hiok hvs hbl hmem
  -- (hNS H7, N5, 2026-12-08) `bootstrap.spec`'s `bootNetOk`: no other member
  have hlone : ∀ k, (U.initMap !! k).isSome → k = cfg.Name' := by
    obtain ⟨sl, hsl⟩ := hone
    intro k hk
    rw [hsl] at hk
    rcases (GMap.lookup_insert_is_Some _ _ _ _).1 hk with h1 | ⟨-, h2⟩
    · exact h1.symm
    · simp at h2
  iintro %Φ Hpre HΦ
  ihave #Hnet := bootNetOk_lone' (GF := GF) cfg U hlone
  iapply (@h rd i1 i2 cfg U γ N Lk Ir hnf hidr hune hU hfips hiok hvs hbl hmem) $$ [Hpre] HΦ
  icases Hpre with ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  iexact Hnet

end weaken

end EtcdGrove
end Perennial

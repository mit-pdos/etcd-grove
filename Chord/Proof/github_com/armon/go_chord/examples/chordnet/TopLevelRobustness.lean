/- Lean-first (no Rocq counterpart).

chord's top-level result (`Chord/Spec/github_com/armon/go_chord/examples/chordnet/TopLevelRobustness.lean`),
over every deployment `d`, every machine crashing and restarting: the crash bridge
(`robust_of_dist_crash_adequacyT`, `Net/Statement/DistCrashAdequacy.lean`, over `netExts` and its crash
interpretation) at the deployment's addresses when `d` is well formed (none otherwise), the start
(`netProto_alloc`, then `chord_start` on a well-formed `d`: every machine's share, persistent), and each
machine's generations from its share and its empty package state (`wp_nodeProg`, over `Node.spec`
from `Link.lean`). A crash gives the next generation its empty package state; the share, persistent,
is kept.
-/
module

public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.TopLevelRobustness
public import Chord.Proof.github_com.armon.go_chord.examples.chordnet.Link
public import Chord.Proof.github_com.armon.go_chord.examples.chordnet.ProgsLinked
public import Net.Statement.DistCrashAdequacy

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net Robustness

namespace github_com.armon.go_chord.examples.chordnet

open github_com.armon.go_chord chord_dist

attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet netExts_hasReflect
  netExts_hasClock netExtsCrashInterp GooseGlobalGS.gooseInvGS

/-- The extensions accept every initial state of their own (`netExts`'). -/
theorem netExtsInitCompat : GooseInitCompat :=
  ⟨Net.net_init_compat, reflect_init_compat, clock_init_compat, trivial⟩

section at_
variable [gctx : GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
variable [chordnet_sem : github_com.armon.go_chord.examples.chordnet.Assumptions]

/-- The bridge at the addresses `addrs`, from a start that gives the machines' share. -/
theorem chord_robust_at (d : chord_dist.Deployment) (σ : Nat → state) (g : GlobalState) (threads bound : Nat)
    (hfips : crypto.fips140.GodebugFips140Off) (hth : threads ≤ 2 ^ 30) (addrs : List GoString) (Hnd : addrs.Nodup)
    (Hok : ∀ a ∈ addrs, addrOk a = true)
    (Hsh : ∀ [G : GooseGlobalGS .hasLC netGF] [π : NetProtoGS],
      ⊢ regCtx (Gg := G) -∗ ([∗list] a ∈ addrs, addrUnset (Gg := G) a) ={⊤}=∗
        □ (⌜d.WF⌝ -∗ chordNet (Gg := G) (isDeplVnode d))) :
    Robust (machines d σ) [] g threads bound := by
  refine robust_of_dist_crash_adequacyT (GF := netGF) addrs (machines d σ) [] g threads bound 0
    (Nat.zero_le _) Hnd Hok
    (fun hg hl => ⟨extsInitgP_of_init netExtsInitCompat hg,
      fun m hm => extsInitP_of_init netExtsInitCompat (hl m hm)⟩) ?_
  intro G _ _
  iintro Hs
  imod netProto_alloc (Gg := G) ⊤ with ⟨%π, #Hreg⟩
  imod Hsh (G := G) (π := π) $$ Hreg Hs with #HS
  imodintro
  iexists (fun _ L => iprop(ownGoState (hG := L.goose_go_stateGS) ∅ ∗
    □ (⌜d.WF⌝ -∗ chordNet (Gg := G) (isDeplVnode d))))
  iexists (fun _ => (iprop(True) : IProp netGF))
  isplitr
  · ipureintro
    intro i m hm L hL _ _ hT
    obtain ⟨_, rfl⟩ := machines_getElem? d σ i m hm
    obtain ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩ := L
    dsimp only at hL
    subst hL
    letI hG : HeapGS .hasLC netGF := ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
    iintro ⟨Hgs, #HS⟩ Htok
    imodintro
    isplitl [Hgs Htok]
    · iapply (wp_nodeProg (hG := hG) hfips (hT ▸ hth) EtcdGrove.chordnet.wp_Node d i) $$ [] Hgs Htok
      iunfold nodeShare
      iexact HS
    · iintro %L' - - Hgs' -
      imodintro
      dsimp only
      iframe Hgs' HS
  isplitr
  · ipureintro
    intro j m hm
    cases hm
  isplitl
  · iapply (BigSepL.bigSepL_intro
      (P := iprop(□ (⌜d.WF⌝ -∗ chordNet (Gg := G) (isDeplVnode d)))) ?_) $$ HS
    intro k m _
    iintro #HS %L - - - Hgs
    imodintro
    dsimp only
    iframe Hgs HS
  · iapply BigSepL.bigSepL_nil.2
    iempintro

end at_

/-- **chord, over every deployment** (see the statement's file). -/
theorem chord_robust : chord_robust.spec := by
  intro gctx lctx sem s0 d σ g threads bound hfips hth
  by_cases hD : d.WF
  · refine chord_robust_at d σ g threads bound hfips hth d.nodes hD.2.2.2 hD.2.2.1 ?_
    intro G π
    iintro #Hreg Hs
    imod chord_start (Gg := G) d hD $$ Hreg Hs with #Hn
    imodintro
    imodintro
    iintro -
    iexact Hn
  · refine chord_robust_at d σ g threads bound hfips hth [] List.nodup_nil (by simp) ?_
    intro G π
    iintro - -
    imodintro
    imodintro
    iintro %hD'
    exact absurd hD' hD

#print axioms chord_robust

end github_com.armon.go_chord.examples.chordnet
end Perennial

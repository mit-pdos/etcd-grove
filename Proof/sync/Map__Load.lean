/-
The proof of `Spec/sync/Map__Load.lean`, over the translated body of Perennial's Go model of `Load`
(`goose/model/overlay/sync/map.go`): `h := m.head.Load(); mapCheckKey(key); return mapLookup(h, key)`. It
takes effect at the atomic load of `head`, where the atomic update commits with the contents unchanged;
the list it loaded is immutable, so the lookup returns what the contents held then.
-/
module

public import Spec.sync.Map__Load
public import Perennial.Proof.sync.atomic.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.sync.Assumptions]

theorem sync.Map.Load.wp_proof : sync.Map.Load.spec (GF := GF) (hG := hG) := by
  intro m k Φ
  iintro #Hinit HAU
  rw [method_unfold]
  wp_call
  wp_auto
  wp_apply_core sync.atomic.Pointer.wp_Load $$ [] [-]
  · iPkgInit
  ihave Hacc := aupd_aacc $$ HAU
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil] at Hacc
  icases Hacc with ⟨%M, Hown, Hcl⟩
  irevert Hown
  dsimp only [Std.Tele.app]
  iintro Hown
  unfold syncMapOwn
  icases Hown with ⟨%h, %es, Hp, #Hl, %Hd⟩
  imodintro
  inext
  iexists h
  iframe Hp
  iintro Hp
  icases Hcl with ⟨-, Hco⟩
  isimp only [tforall_nil, Std.Tele.app, ULift.down] at Hco
  imod Hco $$ [Hp] with HΦ
  · iexists h, es
    iframe Hp Hl
    ipureintro; exact Hd
  imodintro
  subst Hd
  wp_auto
  wp_apply wp_mapCheckKey
  wp_apply (wp_mapLookup h es k) $$ [$Hl]
  iexact HΦ

end proof

end EtcdGrove
end Perennial

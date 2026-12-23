/- The immutable channel fields of io.pipe, shared by both ends. -/
module

public import Proof.io.PipeExact
public import Perennial.Golang.Theory.Chan.Idioms.Broadcast

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.io.PipeExact

open Iris Iris.BI

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [_root_.Perennial.io.Assumptions]

/-- The two handshakes carry offers and acknowledgements. Closing done
announces that the reader has deposited T and makes D available to both ends. -/
def channels (p : Loc) (γ : Names) (T : IProp GF) (size : Nat) (image : List w8 → Prop)
    (D : IProp GF) : IProp GF :=
  iprop(∃ (wr rd done : GoChan) (γw γr γd : ChanNames),
    structFieldRef _root_.Perennial.io.pipe go!"wrCh" p ↦□ wr ∗
    structFieldRef _root_.Perennial.io.pipe go!"rdCh" p ↦□ rd ∗
    structFieldRef _root_.Perennial.io.pipe go!"done" p ↦□ done ∗
    isHandshake γw wr (offer γ size image) iprop(True) ∗
    isHandshake γr rd (ack γ T) iprop(True) ∗
    ownBroadcastChan done γd iprop(ready γ T ∗ D) .Unknown)

instance channels_persistent (p : Loc) (γ : Names) (T : IProp GF) (size : Nat)
    (image : List w8 → Prop) (D : IProp GF) : Persistent (channels p γ T size image D) := by
  unfold channels; infer_instance

end Perennial.EtcdGrove.io.PipeExact

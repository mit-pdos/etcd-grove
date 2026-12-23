/- Allocate the three unbuffered channels and the shared pipe in io.Pipe. -/
module

public import Proof.io.PipeChannels

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.io.PipeExact

open Iris Iris.BI Iris.ProofMode
open _root_.Perennial.io (pipe PipeReader PipeWriter onceError)

/-- The same inner pipe is accessible through either result of io.Pipe. -/
abbrev innerPipe [GooseExts] [GoSemanticsFunctions] (pr : Loc) : Loc := structFieldRef PipeReader go!"pipe" pr

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [_root_.Perennial.io.Assumptions]

/-- Initial fields and the unique permission for sync.Once to close done. -/
def freshClose (p : Loc) (γ : Names) (T D : IProp GF) : IProp GF :=
  iprop(∃ (dc : GoChan) (γd : ChanNames),
    structFieldRef pipe go!"rerr" p ↦ zero_val onceError ∗
    structFieldRef pipe go!"werr" p ↦ zero_val onceError ∗
    structFieldRef pipe go!"once" p ↦ zero_val sync.Once ∗
    structFieldRef pipe go!"done" p ↦□ dc ∗
    ownBroadcastChan dc γd iprop(ready γ T ∗ D) .Pending)

/-- The caller chooses the image criterion, the reader's deposit and what else
a close broadcasts. The writer can start before the reader deposits T. -/
theorem Pipe.wp_proofExact (T : IProp GF) (size : Nat) (image : List w8 → Prop)
    (D : Loc → IProp GF) (hs : 0 < size) :
    {{ (True : IProp GF) }}
      (App (Val (@! _root_.Perennial.io.Pipe)) (Val #()))
    {{ (pr pw : Loc), RET (PairV #pr #pw);
      ∃ γ : Names, ⌜pr = structFieldRef PipeWriter go!"r" pw⌝ ∗
        channels (innerPipe pr) γ T size image (D (innerPipe pr)) ∗
        (∃ γm, sync.isMutex γm (structFieldRef pipe go!"wrMu" (innerPipe pr)) iprop(True)) ∗
        freshClose (innerPipe pr) γ T (D (innerPipe pr)) ∗
        writer γ T false [] ∗ (T ={⊤}=∗ reader γ T size image []) }} := by
  wp_start
  iapply wp_fupd
  wp_auto
  wp_apply chan.wp_make1 (V := GoSlice) as %wr %γw ⟨#Hwr, -, Hw⟩
  wp_apply chan.wp_make1 (V := w64) as %rd %γr ⟨#Hrd, -, Hr⟩
  wp_apply chan.wp_make1 (V := Unit) as %dc %γd ⟨#Hdc, -, Hd⟩
  iStructNamed «$r0»
  iStructNamed r
  iStructNamed pipe
  ipersist wrCh
  ipersist rdCh
  ipersist done
  imod start T size image hs with ⟨%γ, Hwriter, Hreader⟩
  imod start_handshake wr (offer γ size image) iprop(True) γw $$ Hwr Hw with #Hoffer
  imod start_handshake rd (ack γ T) iprop(True) γr $$ Hrd Hr with #Hack
  let p := innerPipe (structFieldRef PipeWriter go!"r" «$r0_ptr»)
  imod alloc_broadcast_chan (E := ⊤) iprop(ready γ T ∗ D p) γd dc $$ Hdc Hd with Hb
  ihave #Hu := ownBroadcastChan_Unknown $$ Hb
  imod sync.init_Mutex iprop(True) ⊤ _ $$ wrMu [] with #Hmu
  · inext; itrivial
  imodintro
  iapply HΦ
  iexists γ
  isplitr
  · ipureintro; rfl
  isplitr
  · unfold channels
    iexists wr, rd, dc, γw, γr, γd
    iframe wrCh rdCh done Hoffer Hack Hu
  iframe Hmu Hwriter Hreader
  unfold freshClose
  iexists dc, γd
  iframe rerr werr once done Hb

end Perennial.EtcdGrove.io.PipeExact

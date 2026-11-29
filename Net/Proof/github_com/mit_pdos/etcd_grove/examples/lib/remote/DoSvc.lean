/-
Lean-first (no Rocq counterpart).

# `Do`'s service: a node's service with which inputs are writes and which outputs are unknown ones

K10-0's §3 (`notes/k8s-dist-k10.md`). `Do` (`Net/Spec/.../lib/remote/Do.lean`) asks its codec which input is
a read (`IsRead`), which answer is an unknown one (`IsUnknown`), and the unknown output of an input
(`Unknown`). Over a store's fixed-value wire (`RBase`) every decoded output is known; over a general
service (`DoSvc`) an output may be an unknown one (a store's error that leaves the write's fate open), which
`Do` returns as unknown. `doCodecOk S cd`: the wire's triples (`wireOk`) and those three; a store's codec is
its service's (`codecOk_doCodecOk`).
-/
module

public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.mit_pdos.etcd_grove.examples.lib.remote

section base
variable [GooseExts]

/-- **`Do`'s service**: a service (`RSvc`), which inputs are writes (`isWrite`: the codec's `IsRead` returns
its negation), which outputs are unknown ones (`isUnk`: the codec's `IsUnknown` of a value describing
the output), and the values the codec's `Unknown` returns for an input (`unkOut`: on the dialer's side;
every answer that is not an output, `unkAns`, is one, by default the only ones: K10-9). -/
structure DoSvc (GF : BundledGFunctors) (I O : Type) extends RSvc GF I O where
  isWrite : I → Bool
  isUnk : O → Bool := fun _ => false
  unkOut : I → GoInterface → Prop := unkAns
  unkAns_out : ∀ i v, unkAns i v → unkOut i v := by intros; assumption

end base

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [Gg : GooseGlobalGS hlc GF]
variable [π : NetProtoGS] [ρ : RemoteGS]
variable {St J I O : Type} [Pos.Countable I] [Pos.Countable O] (R : RBase GF St J I O)

/-- **A store's `Do` service**: its service (`RBase.svc`), its base store's writes, no unknown output. -/
abbrev RBase.doSvc : DoSvc GF I O :=
  { RBase.svc (Gg := Gg) R with
    isWrite := fun i => R.B.isWrite (R.mi i)
    isUnk := fun _ => false
    unkOut := (RBase.svc (Gg := Gg) R).unkAns
    unkAns_out := fun _ _ h => h }

end defs

section ops
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [ρ : RemoteGS]
variable {St J I O : Type} [Pos.Countable I] [Pos.Countable O] (R : RBase GF St J I O)
  (S : DoSvc GF I O)

/-- `cd`'s functions compute `S`'s encodings and decodings (`wireOk`), which inputs are reads (`IsRead` of
a value describing `i` is `!S.isWrite i`), an input's unknown output (`Unknown`: one of `S.unkOut i`), and
which answers are unknown ones (`IsUnknown` of a value the dialer's `DecOut` returns for an output `o`,
`S.ovRcv`, is `S.isUnk o`; of an unknown output, `true`) (persistent). -/
def doCodecOk (cd : remote.Codec) : IProp GF :=
  iprop(wireOk S.toRSvc cd ∗
    (∀ (x : GoInterface) (i : I), {{ S.ivAt x i }} (App (Val #cd.IsRead') (Val #x))
      {{ RET #(!S.isWrite i); True }}) ∗
    (∀ (x : GoInterface) (i : I), {{ S.ivAt x i }} (App (Val #cd.Unknown') (Val #x))
      {{ (v : GoInterface), RET #v; ⌜S.unkOut i v⌝ }}) ∗
    (∀ (v : GoInterface) (o : O), {{ S.ovRcv v o }} (App (Val #cd.IsUnknown') (Val #v))
      {{ RET #(S.isUnk o); True }}) ∗
    (∀ (i : I) (v : GoInterface), ⌜S.unkOut i v⌝ -∗ {{ True }} (App (Val #cd.IsUnknown') (Val #v))
      {{ RET #true; True }}))

instance doCodecOk_persistent (cd : remote.Codec) : Persistent (doCodecOk (hG := hG) S cd) := by
  unfold doCodecOk; infer_instance

/-- A store's codec is its `Do` service's. -/
theorem codecOk_doCodecOk (cd : remote.Codec) :
    codecOk (hG := hG) R cd ⊢ doCodecOk (RBase.doSvc (Gg := hG.goose_globalGS) R) cd := by
  iintro #H
  ihave #Hw : wireOk (RBase.svc (Gg := hG.goose_globalGS) R) cd $$ []
  · iapply (codecOk_wireOk R cd); iexact H
  unfold doCodecOk
  iunfold codecOk at H
  icases H with ⟨-, -, -, -, #HIsRead, #HUnk, #HIsUnkO, #HIsUnkU⟩
  isplitr
  · iexact Hw
  isplitr
  · iintro %x %i !> %Φ %Hx HΦ
    subst Hx
    wp_apply HIsRead $$ %i []
    iapply HΦ
    ipureintro; trivial
  isplitr
  · iintro %x %i !> %Φ %Hx HΦ
    subst Hx
    wp_apply HUnk $$ %i []
    iapply HΦ
    ipureintro; rfl
  isplitr
  · iintro %v %o !> %Φ %Hv HΦ
    subst Hv
    wp_apply HIsUnkO $$ %o []
    iapply HΦ
    ipureintro; trivial
  · iintro %i %v %Hv !> %Φ - HΦ
    subst Hv
    wp_apply HIsUnkU $$ %i []
    iapply HΦ
    ipureintro; trivial

end ops

end github_com.mit_pdos.etcd_grove.examples.lib.remote
end Perennial

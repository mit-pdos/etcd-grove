/-
Port of `election_proof/inv_logger.v` (at feb5c73d4; unchanged since `main`): the `Logger`
interface.

Every `Logger` method used on the election path returns unit and has no observable
effect; `isLogger` is that contract, as triples a client supplies (no axiom).
`Panicf`/`Panic` are only reached on paths shown unreachable, so they get no spec here.
-/
module

public import RaftWitness.Proof.go_etcd_io.raft.v3.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section logger
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The formatting log methods. Deliberately *not* `Panic`/`Panicf`: those do not
return, so a path that reaches one has to be shown unreachable rather than assumed
away. Only the formatting ones (2026-10-11): `isLogger` states each as a call on a
format and an argument slice, which `Info`/`Debug`/`Warning`/`Error` (one variadic
parameter) do not take -- with them in the list `isLogger` held of no `Logger`, and
`RestartNode`/`NewRawNode` (which take it) of no configuration. raft calls those four only
on paths the proof does not cover (`Error` twice: `stepFollower`'s `MsgForgetLeader`
and `releasePendingReadIndexMessages`). -/
def logMethods : List GoString :=
  [go!"Infof", go!"Debugf", go!"Warningf", go!"Errorf"]

/-- One formatting method `meth` of the `Logger` `l`: on any format and argument slice it returns unit
and has no observable effect. -/
def logfOk (l : GoInterfaceOk) (meth : GoString) : IProp GF :=
  iprop(∀ (format : GoString) (args : GoSlice),
    {{ True }}
      (App (App (Val #(methods l.ty meth l.v)) (Val #format)) (Val #args))
    {{ RET #(); True }})

/-- The `Logger` contract: every formatting method returns unit and has no observable
effect. A definition, not an assumption: a `Logger` method call is dispatched through
`#(methods …)` on a client-supplied interface value, so there is no Go function under
verification to specify, and the triples are what a client of raft supplies with its
`Logger` (main's notes/decisions.md, 2026-09-18: interface methods stay with their
predicate). Persistent, as `isStorageWith` is: inside `iprop(…)` a triple is `□ …`.
Until 2026-10-08 `isLogger` was an axiom, with `Logger.wp_logf` a second one.

One conjunct per method of `logMethods`, each naming its method literally (#94 pin32 G1,
2026-12-17; until then `isLoggerAll`, a quantifier over `meth ∈ logMethods`): the same meaning
(`isLogger_of_all`, `isLogger_all`), but the pin gate (`etc/PinCheck.lean`) can read each call's
method name, where under the quantifier it keyed the call `T.?`. -/
def isLogger (l : GoInterfaceOk) : IProp GF :=
  iprop(logfOk l go!"Infof" ∧ logfOk l go!"Debugf" ∧ logfOk l go!"Warningf" ∧ logfOk l go!"Errorf")

/-- `isLogger`'s former statement, a quantifier over `logMethods`: what a provider proves, by a case
split on the method (`isLogger_of_all`). -/
def isLoggerAll (l : GoInterfaceOk) : IProp GF :=
  iprop(∀ (meth : GoString) (_ : meth ∈ logMethods) (format : GoString) (args : GoSlice),
    {{ True }}
      (App (App (Val #(methods l.ty meth l.v)) (Val #format)) (Val #args))
    {{ RET #(); True }})

instance logfOk_persistent (l : GoInterfaceOk) (meth : GoString) :
    Persistent (logfOk (GF := GF) l meth) := by
  unfold logfOk; infer_instance

instance isLogger_persistent (l : GoInterfaceOk) : Persistent (isLogger (GF := GF) l) := by
  unfold isLogger; infer_instance

instance isLoggerAll_persistent (l : GoInterfaceOk) : Persistent (isLoggerAll (GF := GF) l) := by
  unfold isLoggerAll; infer_instance

/-- A logger by every method of `logMethods` is a logger (the providers' introduction). -/
theorem isLogger_of_all (l : GoInterfaceOk) : ⊢ isLoggerAll (GF := GF) l -∗ isLogger l := by
  unfold isLoggerAll isLogger
  iintro #H
  isplit
  · unfold logfOk; iintro %format %args
    iapply H $$ %go!"Infof" %(by simp [logMethods]) %format %args
  isplit
  · unfold logfOk; iintro %format %args
    iapply H $$ %go!"Debugf" %(by simp [logMethods]) %format %args
  isplit
  · unfold logfOk; iintro %format %args
    iapply H $$ %go!"Warningf" %(by simp [logMethods]) %format %args
  · unfold logfOk; iintro %format %args
    iapply H $$ %go!"Errorf" %(by simp [logMethods]) %format %args

/-- A logger answers every method of `logMethods` (the converse of `isLogger_of_all`). -/
theorem isLogger_all (l : GoInterfaceOk) : ⊢ isLogger (GF := GF) l -∗ isLoggerAll l := by
  unfold isLoggerAll isLogger
  iintro #H %meth %Hmeth %format %args
  simp only [logMethods, List.mem_cons, List.mem_nil_iff, or_false] at Hmeth
  rcases Hmeth with rfl | rfl | rfl | rfl
  · icases H with ⟨H1, -⟩
    unfold logfOk; iapply H1 $$ %format %args
  · icases H with ⟨-, H1, -⟩
    unfold logfOk; iapply H1 $$ %format %args
  · icases H with ⟨-, -, H1, -⟩
    unfold logfOk; iapply H1 $$ %format %args
  · icases H with ⟨-, -, -, H1⟩
    unfold logfOk; iapply H1 $$ %format %args

/-- A `Logger` method call, from the contract. -/
theorem Logger.wp_logf (l : GoInterfaceOk) (meth format : GoString) (args : GoSlice)
    (Hmeth : meth ∈ logMethods) :
    {{ isLogger (GF := GF) l }}
      (App (App (Val #(methods l.ty meth l.v)) (Val #format)) (Val #args))
    {{ RET #(); True }} := by
  iintro %Φ #Hlg HΦ
  ihave #Hall := isLogger_all l $$ Hlg
  unfold isLoggerAll
  iapply Hall $$ %meth %Hmeth %format %args %Φ [] HΦ
  ipureintro; trivial

end logger

end EtcdGrove
end Perennial

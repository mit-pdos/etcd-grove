/-
The differential test of the Lean transcription (`HraftCheck.run`,
`Dsverify/Proof/github_com/hashicorp/raft/examples/antithesis/check/Tla/`) against TLC and the
Go checker: on the fixtures `cmd/leanexport` writes (the streams as the Go reader parsed them, a
field written only where it is not the zero value, with TLC's and the Go's verdicts), the Lean
verdict must agree with TLC's as diff_test.go's `agrees` says (kind and event; for a violation the
properties; for TLC's ERROR an `EvalM` error), and so with the Go's. The configuration is the Lean
`configByName` of the fixture's. Not part of the build (outside every lean_lib); run by
`testdata/lean-diff.sh`:

  lake env lean --run examples/dsverify/hraft/examples/antithesis/check/testdata/LeanDiff.lean fixtures.ndjson
-/
import Lean.Data.Json
import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Tla.Check

open Lean Perennial Perennial.EtcdGrove.HraftCheck

def str (s : String) : Str := stringToGoString s

def has (j : Json) (k : String) : Bool := (j.getObjVal? k).toOption.isSome

/-- A field, its zero value where the fixture omits it. -/
def getStr (j : Json) (k : String) : Except String Str :=
  if has j k then do pure (str (← (← j.getObjVal? k).getStr?)) else pure []
def getInt (j : Json) (k : String) : Except String Int :=
  if has j k then do (← j.getObjVal? k).getInt? else pure 0
def getNat (j : Json) (k : String) : Except String Nat :=
  if has j k then do (← j.getObjVal? k).getNat? else pure 0
def getBool (j : Json) (k : String) : Except String Bool :=
  if has j k then do (← j.getObjVal? k).getBool? else pure false
def getObj (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD (Json.mkObj [])
def getArr (j : Json) (k : String) : Except String (List Json) :=
  if has j k then do pure (← (← j.getObjVal? k).getArr?).toList else pure []

def decEntry (e : Json) : Except String Entry := do
  pure { term := ← getInt e "term", type := ← getStr e "type", value := ← getStr e "value" }

def decEntries (j : Json) (k : String) : Except String (List Entry) := do (← getArr j k).mapM decEntry

def decReq (j : Json) : Except String Req := do
  pure { has := ← getNat j "has", bad := ← getNat j "bad", term := ← getInt j "term",
         lastLogIndex := ← getInt j "lastLogIndex", lastLogTerm := ← getInt j "lastLogTerm",
         prevLogIndex := ← getInt j "prevLogIndex", prevLogTerm := ← getInt j "prevLogTerm",
         entries := ← decEntries j "entries", commit := ← getInt j "commit",
         index := ← getInt j "index", lastTerm := ← getInt j "lastTerm" }

def decResp (j : Json) : Except String Resp := do
  pure { has := ← getNat j "has", bad := ← getNat j "bad", granted := ← getBool j "granted",
         success := ← getBool j "success", term := ← getInt j "term" }

def decEvent (j : Json) : Except String Event := do
  let v := getObj j "value"
  pure { has := ← getNat j "has", bad := ← getNat j "bad", e := ← getStr j "e",
         node := ← getStr j "node", term := ← getInt j "term", voteTerm := ← getInt j "voteTerm",
         voteFor := ← getStr j "voteFor", lastIndex := ← getInt j "lastIndex",
         lastTerm := ← getInt j "lastTerm", snapIndex := ← getInt j "snapIndex",
         snapTerm := ← getInt j "snapTerm", firstIndex := ← getInt j "firstIndex",
         key := ← getStr j "key",
         value := { isStr := ← getBool v "isStr", str := ← getStr v "str", int := ← getInt v "int" },
         first := ← getInt j "first", entries := ← decEntries j "entries",
         frm := ← getInt j "from", to := ← getInt j "to", role := ← getStr j "role",
         kind := ← getStr j "kind", peer := ← getStr j "peer", src := ← getStr j "src",
         req := ← decReq (getObj j "req"), resp := ← decResp (getObj j "resp"),
         commit := ← getInt j "commit", index := ← getInt j "index",
         entry := ← decEntry (getObj j "entry") }

def kindName : Kind → String
  | .accepted => "ACCEPTED" | .rejected => "REJECTED" | .violated => "VIOLATED" | .error => "ERROR"

def nameStr (s : Str) : String := String.fromUTF8! (ByteArray.mk (s.map (fun b => b.toNat.toUInt8)).toArray)

/-- diff_test.go's `agrees`, of the Lean result and TLC's line. -/
def agrees (r : EvalM Verdict) (tlc : String) : Bool :=
  match tlc.splitOn " " with
  | "ERROR" :: _ => (match r with | .error _ => true | .ok _ => false)
  | k :: n :: rest =>
    match r with
    | .error _ => false
    | .ok v =>
      let n := n.toInt!
      if k == "ACCEPTED" then v.kind == .accepted && v.k == n
      else if k == "REJECTED" then v.kind == .rejected && v.k == n
      else if k == "VIOLATED" then
        let want := ((rest.headD "").splitOn ",").toArray.qsort (· < ·)
        let got := (v.names.map nameStr).toArray.qsort (· < ·)
        v.kind == .violated && v.k == n && want == got
      else false
  | _ => false

def main (args : List String) : IO UInt32 := do
  let path := args.headD "fixtures.ndjson"
  let lines := (← IO.FS.lines path).filter (· ≠ "")
  let mut agree := 0
  let mut disagree := 0
  for line in lines do
    let r : Except String (String × String × String × EvalM Verdict) := do
      let j ← Json.parse line
      let cfgName ← (← j.getObjVal? "cfg").getStr?
      let some cfg := configByName (str cfgName) | throw s!"unknown configuration {cfgName}"
      let evs ← (← getArr j "events").mapM decEvent
      let g ← j.getObjVal? "go"
      pure (← (← j.getObjVal? "file").getStr?, ← (← j.getObjVal? "tlc").getStr?,
        ← (← g.getObjVal? "kind").getStr?, run cfg evs)
    match r with
    | .error e => IO.println s!"DECODE {e}"; disagree := disagree + 1
    | .ok (file, tlc, goKind, v) =>
      if agrees v tlc then agree := agree + 1
      else
        disagree := disagree + 1
        let lv := match v with
          | .ok v => s!"{kindName v.kind} {v.k} {v.names.map nameStr}"
          | .error e => s!"ERROR {e}"
        IO.println s!"DIFF {file}: Lean {lv}, TLC {tlc.take 120}, Go {goKind}"
  IO.println s!"agree {agree} disagree {disagree}"
  return if disagree == 0 then 0 else 1

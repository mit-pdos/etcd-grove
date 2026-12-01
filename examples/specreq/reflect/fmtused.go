package reflect

// The reflection fmt needs at the verified call sites (#72's survey, 2026-12-01), as four
// requirement snippets in order of need. ReqFmtPrint (fmtprint.go) is the broad target; these are
// the minimal ones that drive the work, each a faithful copy of verified call sites.
//
// Every other verified use of fmt's printing passes predeclared integers, strings, bools, []byte,
// nil, values with an Error() or String() method, or %w errors, which Go's printArg formats without
// reflection (its type switch and handleMethods), except doPrint's reflect.TypeOf(arg).Kind(),
// which reflectExt already has. No verified site passes a float, a non-byte slice, %T, %p or a
// complex value.
//
// Each Req* calls the real fmt: what its users rely on is the exact string, so a panic marks a
// violation.

import (
	"errors"
	"fmt"
)

// ServerID is hashicorp/raft's server ID (configuration.go): a named string without methods.
type ServerID string

// REQ reflect/fmt-named-scalar: %d, %s and %v of named integer and string types with no methods
// print their values (printValue's Int/Uint/String kinds). Users (reached by proofs): bbolt
// tx.go Tx.WriteTo `fmt.Errorf("meta %d copy: %s", i, err)` with i a common.Pgid (named uint64;
// Proof/go_etcd_io/bbolt/Tx__WriteTo.lean); hashicorp/raft raft.go:737
// `fmt.Errorf("cannot find replication state for %s", *id)` and raft.go:999
// `fmt.Errorf("failed to make TimeoutNow RPC to %v: %v", ...)` with a ServerID
// (Dsverify/Proof/github_com/hashicorp/raft/Raft__leaderLoop.lean,
// Raft__leadershipTransfer_.lean).
// Assumes: nothing.
// Specs: none yet; needs R2's ValueOf, Kind and the typed getters Int, Uint, String (doc.go).
func ReqFmtNamedScalar() {
	base := errors.New("short write")
	if s := fmt.Errorf("meta %d copy: %s", Pgid(1), base).Error(); s != "meta 1 copy: short write" {
		panic("fmt-named-scalar: %d of a named uint64: " + s)
	}
	if s := fmt.Errorf("cannot find replication state for %s", ServerID("s2")).Error(); s != "cannot find replication state for s2" {
		panic("fmt-named-scalar: %s of a named string: " + s)
	}
	if s := fmt.Errorf("failed to make TimeoutNow RPC to %v: %v", ServerID("s3"), base).Error(); s != "failed to make TimeoutNow RPC to s3: short write" {
		panic("fmt-named-scalar: %v of a named string: " + s)
	}
}

// Empty is k8s apimachinery's sets.Empty; Set is sets.Set[string] (util/sets: `type Set[T
// comparable] map[T]Empty`).
type Empty struct{}

type Set map[string]Empty

// Quorum is swiftpaxos's replica.Quorum (map[int32]struct{}).
type Quorum map[int32]struct{}

// REQ reflect/fmt-map: %v (and Println's %v) of maps print "map[" then key:value pairs sorted by
// key, then "]" (printValue's Map kind, internal/fmtsort's comparison of string and int keys; the
// values here are strings and empty structs). Users: k8s client-go listers/apps/v1
// daemonset_expansion.go GetPodDaemonSets (`%v` of a pod's labels, map[string]string; the axiom
// wp_Errorf_labelArgs, Proof/k8s_io/client_go/listers/apps/v1/ErrorfLabels.lean); client-go
// tools/cache/thread_safe_store.go storeIndex.addIndexers (`"indexer conflict: %v"` of a sets.Set[string]; the axiom
// wp_Errorf_setArgs, Proof/k8s_io/client_go/tools/cache/ErrorfSet.lean); swiftpaxos
// swift/recovery.go:704 (`log.Println("FQ:", r.FQ, "SQ:", r.SQ)`, over the no-op log model).
// Assumes: nothing.
// Specs: none yet; needs R2's MapRange (or MapKeys and MapIndex), Kind, NumField (0, for {}),
// the typed getters String and Int, and fmtsort (doc.go).
func ReqFmtMap() {
	labels := map[string]string{"tier": "web", "app": "x"}
	if s := fmt.Errorf("could not find daemon set for pod %s in namespace %s with labels: %v", "p", "ns", labels).Error(); s != "could not find daemon set for pod p in namespace ns with labels: map[app:x tier:web]" {
		panic("fmt-map: %v of map[string]string: " + s)
	}
	conflict := Set{"b": {}, "a": {}}
	if s := fmt.Errorf("indexer conflict: %v", conflict).Error(); s != "indexer conflict: map[a:{} b:{}]" {
		panic("fmt-map: %v of a sets.Set[string]: " + s)
	}
	q := Quorum{3: {}, 1: {}}
	if s := fmt.Sprintln("FQ:", q); s != "FQ: map[1:{} 3:{}]\n" {
		panic("fmt-map: Println of a map[int32]struct{}: " + s)
	}
}

// NodeMeta is go-craq's transport.NodeMeta (transport.go:64).
type NodeMeta struct {
	IsHead, IsTail   bool
	Prev, Next, Tail string
}

// REQ reflect/fmt-struct: %+v of a pointer to a struct at depth 0 prints "&{" then each field's
// name, ":" and its value, then "}" (printValue's Pointer and Struct kinds, Type().Field(i).Name).
// User: go-craq node.go:345 (`n.log.Printf("Received metadata update: %+v\n", meta)`, meta a *transport.NodeMeta; the axiom
// LoggerPrintf.wp_proof, Dsverify/Proof/github_com/despreston/go_craq/Craq/LogAx.lean, at
// Craq/Node/Update.lean:326).
// Assumes: nothing.
// Specs: none yet; needs R1's NumField and Field(i).Name, and R2's Elem, Field, Kind, the typed
// getters Bool and String (doc.go).
func ReqFmtStruct() {
	meta := &NodeMeta{IsTail: true, Prev: "a:1", Tail: "c:3"}
	if s := fmt.Sprintf("Received metadata update: %+v\n", meta); s != "Received metadata update: &{IsHead:false IsTail:true Prev:a:1 Next: Tail:c:3}\n" {
		panic("fmt-struct: %+v of a *struct: " + s)
	}
}

// Item is go-craq's store.Item (store.go:57).
type Item struct {
	Version   uint64
	Committed bool
	Value     []byte
	Key       string
}

// REQ reflect/fmt-go-syntax: %#v prints a value as Go syntax: a pointer to a struct as "&" then
// the package-qualified type name and its fields with names, each in Go syntax (integers in hex,
// strings quoted, []byte as []uint8{...}); an error made by errors.New prints its unexported field
// (printValue at sharpV: Type().String(), Field(i).Name, a read-only Value's getters). Users:
// go-craq node.go:94, 169, 183, 240, 246, 258, 264 (`%#v` of errors) and node.go:169/391 (`%#v` of
// store items), through the axiom LoggerPrintf.wp_proof (Craq/LogAx.lean; Craq/Node/Update.lean:216,
// CommitM.lean:149, Start.lean:213, ReqProp.lean:572, :642).
// Assumes: nothing.
// Specs: none yet; needs R1's String of named types, NumField, Field(i).Name, and R2's Elem, Field
// (read-only for an unexported field), the typed getters Uint, Bool, String, Bytes, Len, Index
// (doc.go).
func ReqFmtGoSyntax() {
	err := errors.New("no successor")
	if s := fmt.Sprintf("Error: %#v", err); s != `Error: &errors.errorString{s:"no successor"}` {
		panic("fmt-go-syntax: %#v of an errors.New error: " + s)
	}
	item := &Item{Version: 2, Committed: true, Value: []byte("v"), Key: "k"}
	if s := fmt.Sprintf("%#v", item); s != `&reflect.Item{Version:0x2, Committed:true, Value:[]uint8{0x76}, Key:"k"}` {
		panic("fmt-go-syntax: %#v of a *struct: " + s)
	}
}

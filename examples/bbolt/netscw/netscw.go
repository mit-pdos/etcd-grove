// Package netscw is a self-checking workload (scw) for bbolt over the network: a server that
// serves bbolt's transactions on a machine that may crash and restart at any step, and a checker,
// on a machine that never crashes, that runs transactions against it from goroutines it forks
// without end, records their history, and panics unless the history is strictly serializable and
// every acknowledged commit durable. Its top-level theorem says no machine ever panics.
//
// The deployment has two machines, each running one function of this package on the same
// Deployment value:
//
//   - Server(d): real bbolt (the fork etc/goose.py's project bbolt pins) over the machine's files,
//     the database d.Dir/db, serving at d.Server (server.go);
//   - Check(d): the checker (check.go).
//
// The checker is the most general client of bbolt's transactions it can be over one connection
// per transaction: one-shot transactions (db.Update, db.View) of random operations, and
// interactive sessions (db.Begin, then operations, then Commit or Rollback, each a round trip),
// so that read transactions stay open while writers commit and the writer's lock is held across
// round trips. The operations (model.go): Get, Put, Delete, a conditional Put, a cursor's range
// scan (forward or backward), a dump by ForEach, creating and deleting buckets at any depth
// (top-level ones included), on a few names, with values of random sizes up to several pages
// (overflow pages). It checks in rounds (Check): each round's history, from the database the
// previous round's audit read, by porcupine against bbolt's model.
package netscw

import "github.com/mit-pdos/etcd-grove/examples/lib/scw"

// Deployment is what every machine's program is given.
type Deployment struct {
	// Server is the server's address.
	Server string
	// Dir is the directory the server keeps its database in (the file Dir/db), on its own machine.
	Dir string
}

// WellFormed says whether every program can run on d: the server's address is valid
// (scw.AddrOk). Every program returns at once on a d that is not well formed.
func WellFormed(d Deployment) bool {
	return scw.AddrOk(d.Server)
}

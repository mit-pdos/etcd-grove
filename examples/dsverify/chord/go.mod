// The chord case study (notes/chord-plain-plan.md): armon/go-chord at 725de0d (the clone
// /shared/go-chord), MIT-licensed, with our self-checking workload examples/chordnet. go-chord
// predates Go modules; this file is ours.
module github.com/armon/go-chord

go 1.27

replace github.com/mit-pdos/etcd-grove/examples/lib/scw => ../../lib/scw

require github.com/mit-pdos/etcd-grove/examples/lib/scw v0.0.0-00010101000000-000000000000

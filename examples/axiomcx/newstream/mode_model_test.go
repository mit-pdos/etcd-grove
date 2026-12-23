//go:build grpcmodel

package newstream

// model: the tests run against this repository's model of grpc, which does not model compression.
const model = true

var compressors []optCase

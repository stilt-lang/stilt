kind: fix

The inlay hints of a file of many functions come at once: a file of 2,000 short functions took over half a minute, since each function read the whole file again.

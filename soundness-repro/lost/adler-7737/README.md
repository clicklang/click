Lost true proof (nightly only): the Adler-32 `small_batch_compute` proof verifies on c038df4a (161 proofs, 34 s) and fails from
7014346c on (#7737, the next merge). Lane 24: 10 of 15 `small_batch_compute` tests fail there.
To run: copy borrow.click into design/adler32/project/adler2/ and run `click verify borrow.click` there with a release build.

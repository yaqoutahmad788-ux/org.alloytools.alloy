module smart_healthcare_iot

enum Status { NORMAL, ABNORMAL }
enum Reason { LOW_SPO2, ABNORMAL_HR, HIGH_TEMP }

sig VitalReading {
  heartRate: Int,
  temperatureC: Int,   // 378 = 37.8 C
  spo2: Int,
  status: Status
}

sig Patient {
  id: one Int,
  latest: lone VitalReading
}

sig Alert {
  patient: one Patient,
  reading: one VitalReading,
  reason: one Reason
}

fact ValidReadingsAndRules {
  all r: VitalReading {
    r.spo2 >= 0 and r.spo2 <= 100
    r.heartRate >= 0 and r.heartRate <= 220
    (r.heartRate < 60 or r.heartRate > 100 or r.spo2 < 94 or r.temperatureC >= 378)
      implies r.status = ABNORMAL
      else r.status = NORMAL
  }

  all a: Alert {
    a.reading in a.patient.latest
    a.reading.status = ABNORMAL
  }
}

assert NoAlertForNormalReading {
  no a: Alert | a.reading.status = NORMAL
}

check NoAlertForNormalReading for 5 but 10 Int

pred ShowAlert { some Alert }
run ShowAlert for 5 but 10 Int

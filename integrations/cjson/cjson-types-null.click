verifying "cJSON.c";

cJSON_bool cJSON_IsInvalid(const cJSON* const item) {
    requires item == 0;
    ensures result == 0;
}

cJSON_bool cJSON_IsFalse(const cJSON* const item) {
    requires item == 0;
    ensures result == 0;
}

cJSON_bool cJSON_IsTrue(const cJSON* const item) {
    requires item == 0;
    ensures result == 0;
}

cJSON_bool cJSON_IsBool(const cJSON* const item) {
    requires item == 0;
    ensures result == 0;
}

cJSON_bool cJSON_IsNull(const cJSON* const item) {
    requires item == 0;
    ensures result == 0;
}

cJSON_bool cJSON_IsNumber(const cJSON* const item) {
    requires item == 0;
    ensures result == 0;
}

cJSON_bool cJSON_IsString(const cJSON* const item) {
    requires item == 0;
    ensures result == 0;
}

cJSON_bool cJSON_IsArray(const cJSON* const item) {
    requires item == 0;
    ensures result == 0;
}

cJSON_bool cJSON_IsObject(const cJSON* const item) {
    requires item == 0;
    ensures result == 0;
}

cJSON_bool cJSON_IsRaw(const cJSON* const item) {
    requires item == 0;
    ensures result == 0;
}

char* cJSON_GetStringValue(const cJSON* const item) {
    requires item == 0;
    ensures result == 0;
}
